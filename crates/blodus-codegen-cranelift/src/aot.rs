//! Emisión AOT de archivos objeto nativos (`cranelift-object`) y enlazado vía `blodus-pal`.

use std::fs;
use std::path::Path;

use blodus_hir::{HirModule, NodeId};
use blodus_pal::{NativePal, PlatformToolchain};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::types as clif_types;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{default_libcall_names, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use target_lexicon::Triple;

use crate::error::CraneliftError;
use crate::lower::{declare_and_define, CompileMode, DeclaredFn};
use crate::runtime::RuntimeRegistry;
use crate::types::ScalarTy;

/// Tipo de archivo objeto nativo generado en modo AOT.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectKind {
    /// Incluye punto de entrada C `main() -> i32` listo para enlazar como ejecutable.
    Executable,
    /// Exporta únicamente las funciones Blodus declaradas en el módulo.
    Library,
}

/// Devuelve la extensión nativa de archivos objeto según `blodus-pal` (`o` o `obj`).
pub fn object_file_extension() -> &'static str {
    NativePal::native_object_profile().object_extension
}

/// Compila un `HirModule` a los bytes de un archivo objeto nativo para la máquina anfitriona.
pub fn emit_object(hir: &HirModule, kind: ObjectKind) -> Result<Vec<u8>, CraneliftError> {
    let profile = NativePal::native_object_profile();
    let mut flag_builder = settings::builder();
    flag_builder
        .set("opt_level", "speed")
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
    flag_builder
        .set(
            "is_pic",
            if profile.position_independent {
                "true"
            } else {
                "false"
            },
        )
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

    let isa = cranelift_codegen::isa::lookup(Triple::host())
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

    let obj_builder = ObjectBuilder::new(isa, "blodus_program", default_libcall_names())
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
    let mut module = ObjectModule::new(obj_builder);

    let registry = RuntimeRegistry::with_default_symbols();
    match kind {
        ObjectKind::Executable => {
            let declared = declare_and_define(
                &mut module,
                hir,
                CompileMode::Program,
                &registry,
                Linkage::Local,
            )?;
            let user_main = declared.get(&NodeId::from("main")).ok_or_else(|| {
                CraneliftError::Unsupported(
                    "Se requiere una función 'main' de nivel superior sin parámetros".to_string(),
                )
            })?;
            define_c_entry_point(&mut module, user_main)?;
        }
        ObjectKind::Library => {
            let _ = declare_and_define(
                &mut module,
                hir,
                CompileMode::Library,
                &registry,
                Linkage::Export,
            )?;
        }
    }

    let product = module.finish();
    product
        .emit()
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))
}

/// Emite el punto de entrada C estándar `main() -> i32` que invoca la función `main` del usuario
/// e imprime su valor de retorno mediante `puts` (libc).
///
/// Sirve además como referencia de helper de runtime escrito directamente en Cranelift IR
/// (incluyendo un bucle `itoa` con bloques básicos) para la Parte 2.
pub(crate) fn define_c_entry_point(
    module: &mut ObjectModule,
    user_main: &DeclaredFn,
) -> Result<(), CraneliftError> {
    let ptr_ty = module.target_config().pointer_type();

    let mut entry_sig = module.make_signature();
    entry_sig.returns.push(AbiParam::new(clif_types::I32));
    let entry_id = module
        .declare_function("main", Linkage::Export, &entry_sig)
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

    let puts_id = if user_main.sig.ret.is_some() {
        let mut puts_sig = module.make_signature();
        puts_sig.params.push(AbiParam::new(ptr_ty));
        puts_sig.returns.push(AbiParam::new(clif_types::I32));
        Some(
            module
                .declare_function("puts", Linkage::Import, &puts_sig)
                .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?,
        )
    } else {
        None
    };

    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    ctx.func.signature = entry_sig;

    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.switch_to_block(entry);

        let user_ref = module.declare_func_in_func(user_main.func_id, builder.func);
        let call = builder.ins().call(user_ref, &[]);

        if let (Some(ret_ty), Some(puts_fn)) = (user_main.sig.ret, puts_id) {
            let ret_val = builder.inst_results(call)[0];
            let puts_ref = module.declare_func_in_func(puts_fn, builder.func);
            let slot = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                32,
                0,
            ));
            let base = builder.ins().stack_addr(ptr_ty, slot, 0);
            let trusted = MemFlagsData::trusted();

            if ret_ty == ScalarTy::Bool {
                let true_blk = builder.create_block();
                let false_blk = builder.create_block();
                let print_blk = builder.create_block();
                builder.ins().brif(ret_val, true_blk, &[], false_blk, &[]);

                builder.switch_to_block(true_blk);
                write_bytes_to_stack(&mut builder, base, b"true\0", trusted);
                builder.ins().jump(print_blk, &[]);

                builder.switch_to_block(false_blk);
                write_bytes_to_stack(&mut builder, base, b"false\0", trusted);
                builder.ins().jump(print_blk, &[]);

                builder.switch_to_block(print_blk);
                builder.ins().call(puts_ref, &[base]);
            } else {
                // Conversión entera -> ASCII decimal (itoa) en bucle sobre el slot de 32 bytes.
                let ret_clif = ret_ty.clif_type(ptr_ty);
                let val_i64 = if ret_clif == clif_types::I64 {
                    ret_val
                } else if ret_ty.is_signed() {
                    builder.ins().sextend(clif_types::I64, ret_val)
                } else {
                    builder.ins().uextend(clif_types::I64, ret_val)
                };

                let (neg, mag) = if ret_ty.is_signed() {
                    let zero = builder.ins().iconst(clif_types::I64, 0);
                    let is_neg = builder.ins().icmp(IntCC::SignedLessThan, val_i64, zero);
                    let negated = builder.ins().isub(zero, val_i64);
                    let abs_val = builder.ins().select(is_neg, negated, val_i64);
                    (is_neg, abs_val)
                } else {
                    (builder.ins().iconst(clif_types::I8, 0), val_i64)
                };

                let nul = builder.ins().iconst(clif_types::I8, 0);
                builder.ins().store(trusted, nul, base, 31);

                let pos_var = builder.declare_var(ptr_ty);
                let rem_var = builder.declare_var(clif_types::I64);
                let init_pos = builder.ins().iconst(ptr_ty, 31);
                builder.def_var(pos_var, init_pos);
                builder.def_var(rem_var, mag);

                let loop_body = builder.create_block();
                let after_digits = builder.create_block();
                let write_minus = builder.create_block();
                let print_buf = builder.create_block();

                builder.ins().jump(loop_body, &[]);

                builder.switch_to_block(loop_body);
                let cur_pos = builder.use_var(pos_var);
                let next_pos = builder.ins().iadd_imm_s(cur_pos, -1);
                builder.def_var(pos_var, next_pos);
                let cur_val = builder.use_var(rem_var);
                let digit_i64 = builder.ins().urem_imm_u(cur_val, 10);
                let quot = builder.ins().udiv_imm_u(cur_val, 10);
                builder.def_var(rem_var, quot);
                let digit_i8 = builder.ins().ireduce(clif_types::I8, digit_i64);
                let ch = builder.ins().iadd_imm_u(digit_i8, i64::from(b'0'));
                let dst = builder.ins().iadd(base, next_pos);
                builder.ins().store(trusted, ch, dst, 0);
                let more = builder.ins().icmp_imm_u(IntCC::NotEqual, quot, 0);
                builder.ins().brif(more, loop_body, &[], after_digits, &[]);

                builder.switch_to_block(after_digits);
                builder.ins().brif(neg, write_minus, &[], print_buf, &[]);

                builder.switch_to_block(write_minus);
                let p = builder.use_var(pos_var);
                let p2 = builder.ins().iadd_imm_s(p, -1);
                builder.def_var(pos_var, p2);
                let minus_dst = builder.ins().iadd(base, p2);
                let minus = builder.ins().iconst(clif_types::I8, i64::from(b'-'));
                builder.ins().store(trusted, minus, minus_dst, 0);
                builder.ins().jump(print_buf, &[]);

                builder.switch_to_block(print_buf);
                let final_pos = builder.use_var(pos_var);
                let str_ptr = builder.ins().iadd(base, final_pos);
                builder.ins().call(puts_ref, &[str_ptr]);
            }
        }

        let zero_exit = builder.ins().iconst(clif_types::I32, 0);
        builder.ins().return_(&[zero_exit]);
        builder.seal_all_blocks();
        builder.finalize(module.target_config());
    }

    module
        .define_function(entry_id, &mut ctx)
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
    module.clear_context(&mut ctx);
    Ok(())
}

fn write_bytes_to_stack(
    builder: &mut FunctionBuilder<'_>,
    base: cranelift_codegen::ir::Value,
    bytes: &[u8],
    flags: MemFlagsData,
) {
    for (i, &b) in bytes.iter().enumerate() {
        let ch = builder.ins().iconst(clif_types::I8, i64::from(b));
        builder.ins().store(flags, ch, base, i as i32);
    }
}

/// Enlaza uno o varios archivos objeto en un ejecutable nativo delegando en `blodus-pal`.
pub fn link_executable(objects: &[&Path], output: &Path) -> Result<(), CraneliftError> {
    if let Some(parent) = output.parent() {
        if !parent.as_os_str().is_empty() && !parent.exists() {
            fs::create_dir_all(parent).map_err(|e| {
                CraneliftError::Io(format!(
                    "no se pudo crear el directorio '{}': {e}",
                    parent.display()
                ))
            })?;
        }
    }
    NativePal::link_executable(objects, output).map_err(CraneliftError::from)
}

/// Emite el archivo objeto nativo en `object_path` y lo enlaza en `exe_path`.
pub fn build_executable(
    hir: &HirModule,
    object_path: &Path,
    exe_path: &Path,
) -> Result<(), CraneliftError> {
    if let Some(parent) = object_path.parent() {
        if !parent.as_os_str().is_empty() && !parent.exists() {
            fs::create_dir_all(parent).map_err(|e| {
                CraneliftError::Io(format!(
                    "no se pudo crear el directorio '{}': {e}",
                    parent.display()
                ))
            })?;
        }
    }

    let bytes = emit_object(hir, ObjectKind::Executable)?;
    fs::write(object_path, bytes).map_err(|e| {
        CraneliftError::Io(format!(
            "no se pudo escribir el archivo objeto '{}': {e}",
            object_path.display()
        ))
    })?;

    link_executable(&[object_path], exe_path)
}
