//! Verificador estático de tipos, ciclos recursivos (`E3006`) y exhaustividad de `match` (`E3005`).

use std::collections::{BTreeMap, BTreeSet};

use blodus_ast::{
    AccessMode, BaseType, BinaryOp, Diagnostic, DiagnosticPhase, Field, PatternBindingKind,
    PatternKind, Span, TypeExpr, UnaryOp,
};

use crate::effects::resolve_callee;
use crate::hir::{
    HirBlock, HirEnum, HirExpr, HirExprKind, HirMatchArmBody, HirModule, HirNode, HirNodeKind,
    HirStmt, HirStmtKind, NodeId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
enum Ty {
    Int { signed: bool, bits: u8 },
    IntLit,
    Float(u8),
    FloatLit,
    Bool,
    Str,
    String,
    Arena,
    Slice(Box<Ty>),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Struct(NodeId),
    Enum(NodeId),
    ImplicitEnum(String),
    Component(NodeId),
    QueryEntity(NodeId),
    ComponentAccess { comp_id: NodeId, writable: bool },
    Unit,
    Never,
    Unknown,
}

impl Ty {
    fn display_name(&self) -> String {
        match self {
            Ty::Int {
                signed: true,
                bits: 128,
            } => "i128".to_string(),
            Ty::Int { signed: true, bits } => format!("i{bits}"),
            Ty::Int {
                signed: false,
                bits: 128,
            } => "u128".to_string(),
            Ty::Int {
                signed: false,
                bits,
            } => format!("u{bits}"),
            Ty::IntLit => "{int}".to_string(),
            Ty::Float(bits) => format!("f{bits}"),
            Ty::FloatLit => "{float}".to_string(),
            Ty::Bool => "bool".to_string(),
            Ty::Str => "str".to_string(),
            Ty::String => "String".to_string(),
            Ty::Arena => "Arena".to_string(),
            Ty::Slice(elem) => format!("[{}]", elem.display_name()),
            Ty::Option(inner) => format!("Option<{}>", inner.display_name()),
            Ty::Result(ok, err) => {
                format!("Result<{}, {}>", ok.display_name(), err.display_name())
            }
            Ty::Struct(id) | Ty::Enum(id) | Ty::Component(id) => id.as_str().to_string(),
            Ty::ImplicitEnum(name) => name.clone(),
            Ty::QueryEntity(_) => "query_entity".to_string(),
            Ty::ComponentAccess { comp_id, .. } => comp_id.as_str().to_string(),
            Ty::Unit => "()".to_string(),
            Ty::Never => "!".to_string(),
            Ty::Unknown => "{unknown}".to_string(),
        }
    }

    fn is_integer(&self) -> bool {
        matches!(self, Ty::Int { .. } | Ty::IntLit)
    }

    fn is_float(&self) -> bool {
        matches!(self, Ty::Float(_) | Ty::FloatLit)
    }

    fn is_numeric(&self) -> bool {
        self.is_integer() || self.is_float()
    }
}

#[derive(Debug, Clone)]
struct VarInfo {
    ty: Ty,
    mutable: bool,
}

struct ScopeStack {
    scopes: Vec<BTreeMap<String, VarInfo>>,
}

impl ScopeStack {
    fn new() -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
        }
    }

    fn push(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    fn insert(&mut self, name: String, ty: Ty, mutable: bool) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, VarInfo { ty, mutable });
        }
    }

    fn lookup(&self, name: &str) -> Option<&VarInfo> {
        for scope in self.scopes.iter().rev() {
            if let Some(info) = scope.get(name) {
                return Some(info);
            }
        }
        None
    }

    fn refine_int_lit(&mut self, name: &str, concrete: &Ty) {
        if !matches!(concrete, Ty::Int { .. } | Ty::Float(_)) {
            return;
        }
        for scope in self.scopes.iter_mut().rev() {
            if let Some(info) = scope.get_mut(name) {
                if (matches!(info.ty, Ty::IntLit) && concrete.is_integer())
                    || (matches!(info.ty, Ty::FloatLit) && concrete.is_float())
                {
                    info.ty = concrete.clone();
                }
                return;
            }
        }
    }
}

/// Ejecuta detección de ciclos (`E3006`), chequeo de tipos (`E3007`) y exhaustividad (`E3005`).
pub fn check_types(module: &HirModule) -> Vec<Diagnostic> {
    let mut checker = TypeChecker {
        module,
        diagnostics: Vec::new(),
        cyclic_nodes: BTreeSet::new(),
    };
    checker.run();
    checker.diagnostics
}

struct TypeChecker<'a> {
    module: &'a HirModule,
    diagnostics: Vec<Diagnostic>,
    cyclic_nodes: BTreeSet<NodeId>,
}

impl<'a> TypeChecker<'a> {
    fn run(&mut self) {
        self.validate_type_declarations();
        self.detect_type_cycles();

        for id in &self.module.order {
            let Some(node) = self.module.get(id) else {
                continue;
            };
            match &node.kind {
                HirNodeKind::Function(f) => {
                    self.check_function(node, f);
                }
                HirNodeKind::System(s) => {
                    self.check_system(node, s);
                }
                HirNodeKind::Type(_)
                | HirNodeKind::Struct(_)
                | HirNodeKind::Enum(_)
                | HirNodeKind::Component(_) => {}
            }
        }
    }

    fn emit_e3007(&mut self, node_id: &NodeId, span: Span, message: impl Into<String>) {
        self.diagnostics.push(
            Diagnostic::error(DiagnosticPhase::Hir, "E3007", span, message)
                .with_node_id(node_id.as_str()),
        );
    }

    fn emit_e3009(&mut self, node_id: &NodeId, span: Span, message: impl Into<String>) {
        self.diagnostics.push(
            Diagnostic::error(DiagnosticPhase::Hir, "E3009", span, message)
                .with_kind("invalid_try_operator")
                .with_node_id(node_id.as_str()),
        );
    }

    fn validate_type_expr(&mut self, owner_id: &NodeId, ty: &TypeExpr) {
        if let Some(elem) = ty.slice_elem() {
            self.validate_type_expr(owner_id, elem);
            return;
        }
        match ty.name.as_str() {
            "Option" => {
                if ty.type_args.len() != 1 {
                    self.emit_e3007(
                        owner_id,
                        ty.span.clone(),
                        format!(
                            "'Option' requiere exactamente 1 argumento de tipo, se encontraron {}",
                            ty.type_args.len()
                        ),
                    );
                }
            }
            "Result" => {
                if ty.type_args.len() != 2 {
                    self.emit_e3007(
                        owner_id,
                        ty.span.clone(),
                        format!(
                            "'Result' requiere exactamente 2 argumentos de tipo, se encontraron {}",
                            ty.type_args.len()
                        ),
                    );
                }
            }
            _ => {
                if !ty.type_args.is_empty() {
                    self.emit_e3007(
                        owner_id,
                        ty.span.clone(),
                        format!("El tipo '{}' no acepta argumentos de tipo", ty.name),
                    );
                }
            }
        }
        for arg in &ty.type_args {
            self.validate_type_expr(owner_id, arg);
        }
    }

    fn validate_type_declarations(&mut self) {
        for id in &self.module.order {
            let Some(node) = self.module.get(id) else {
                continue;
            };
            match &node.kind {
                HirNodeKind::Struct(s) => {
                    self.check_duplicate_fields(id, &s.fields);
                    for f in &s.fields {
                        self.validate_type_expr(id, &f.ty);
                    }
                }
                HirNodeKind::Type(t) => {
                    if let BaseType::Struct(fields) = &t.base_type {
                        self.check_duplicate_fields(id, fields);
                        for f in fields {
                            self.validate_type_expr(id, &f.ty);
                        }
                    }
                }
                HirNodeKind::Component(c) => {
                    self.check_duplicate_fields(id, &c.fields);
                    for f in &c.fields {
                        self.validate_type_expr(id, &f.ty);
                    }
                }
                HirNodeKind::Enum(e) => {
                    let mut seen = BTreeSet::new();
                    for v in &e.variants {
                        if !seen.insert(v.name.clone()) {
                            self.emit_e3007(
                                id,
                                v.span.clone(),
                                format!("Variante duplicada '{}' en enum '{}'", v.name, e.name),
                            );
                        }
                        for fty in &v.fields {
                            self.validate_type_expr(id, fty);
                        }
                    }
                }
                HirNodeKind::Function(_) | HirNodeKind::System(_) => {}
            }
        }
    }

    fn check_duplicate_fields(&mut self, owner_id: &NodeId, fields: &[Field]) {
        let mut seen = BTreeSet::new();
        for f in fields {
            if !seen.insert(f.name.clone()) {
                self.emit_e3007(
                    owner_id,
                    f.span.clone(),
                    format!("Campo duplicado '{}' en '{}'", f.name, owner_id),
                );
            }
        }
    }

    fn detect_type_cycles(&mut self) {
        // Construir grafo de dependencias por valor (sin indirección de slices `[T]`).
        let mut adj: BTreeMap<NodeId, Vec<NodeId>> = BTreeMap::new();
        for id in &self.module.order {
            let Some(node) = self.module.get(id) else {
                continue;
            };
            let caller_mod = node.hot_module.as_deref();
            let mut edges = Vec::new();
            match &node.kind {
                HirNodeKind::Type(t) => match &t.base_type {
                    BaseType::Named(base) => {
                        if let Some(target) = self.resolve_nominal_type_id(caller_mod, base) {
                            edges.push(target);
                        }
                    }
                    BaseType::Struct(fields) => {
                        for f in fields {
                            self.collect_direct_type_edge(caller_mod, &f.ty, &mut edges);
                        }
                    }
                },
                HirNodeKind::Struct(s) => {
                    for f in &s.fields {
                        self.collect_direct_type_edge(caller_mod, &f.ty, &mut edges);
                    }
                }
                HirNodeKind::Enum(e) => {
                    for v in &e.variants {
                        for fty in &v.fields {
                            self.collect_direct_type_edge(caller_mod, fty, &mut edges);
                        }
                    }
                }
                HirNodeKind::Component(_) | HirNodeKind::Function(_) | HirNodeKind::System(_) => {
                    continue;
                }
            }
            adj.insert(id.clone(), edges);
        }

        let mut color: BTreeMap<NodeId, u8> = BTreeMap::new(); // 0=white, 1=gray, 2=black
        let mut stack: Vec<NodeId> = Vec::new();
        let mut reported_cycles: BTreeSet<String> = BTreeSet::new();

        for id in &self.module.order {
            if !adj.contains_key(id) {
                continue;
            }
            if color.get(id).copied().unwrap_or(0) == 0 {
                self.dfs_cycle(id, &adj, &mut color, &mut stack, &mut reported_cycles);
            }
        }
    }

    fn collect_direct_type_edge(
        &self,
        caller_mod: Option<&str>,
        ty: &TypeExpr,
        out: &mut Vec<NodeId>,
    ) {
        // `[T]` provee indirección (fat pointer), por lo que NO crea un ciclo de tamaño infinito.
        if ty.slice_elem().is_some() {
            return;
        }
        for arg in &ty.type_args {
            self.collect_direct_type_edge(caller_mod, arg, out);
        }
        if let Some(target) = self.resolve_nominal_type_id(caller_mod, &ty.name) {
            out.push(target);
        }
    }

    fn dfs_cycle(
        &mut self,
        cur: &NodeId,
        adj: &BTreeMap<NodeId, Vec<NodeId>>,
        color: &mut BTreeMap<NodeId, u8>,
        stack: &mut Vec<NodeId>,
        reported: &mut BTreeSet<String>,
    ) {
        color.insert(cur.clone(), 1);
        stack.push(cur.clone());

        if let Some(neighbors) = adj.get(cur) {
            for next in neighbors {
                match color.get(next).copied().unwrap_or(0) {
                    0 => self.dfs_cycle(next, adj, color, stack, reported),
                    1 => {
                        if let Some(pos) = stack.iter().position(|n| n == next) {
                            let mut cycle: Vec<NodeId> = stack[pos..].to_vec();
                            for c in &cycle {
                                self.cyclic_nodes.insert(c.clone());
                            }
                            cycle.push(next.clone());
                            let chain = cycle
                                .iter()
                                .map(|n| n.as_str())
                                .collect::<Vec<_>>()
                                .join(" -> ");
                            if reported.insert(chain.clone()) {
                                let root = &cycle[0];
                                let span = self
                                    .module
                                    .get(root)
                                    .map(|n| n.span.clone())
                                    .unwrap_or_else(|| Span::new("<hir>", 0, 0, 1, 1));
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        DiagnosticPhase::Hir,
                                        "E3006",
                                        span,
                                        format!(
                                            "Ciclo de tipos recursivo de tamaño infinito: {chain}"
                                        ),
                                    )
                                    .with_kind("recursive_type_cycle")
                                    .with_node_id(root.as_str()),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        stack.pop();
        color.insert(cur.clone(), 2);
    }

    fn resolve_nominal_type_id(&self, caller_mod: Option<&str>, name: &str) -> Option<NodeId> {
        if let Some(mod_name) = caller_mod {
            let qualified = NodeId::new(format!("{mod_name}::{name}"));
            if let Some(node) = self.module.get(&qualified) {
                if matches!(
                    node.kind,
                    HirNodeKind::Type(_)
                        | HirNodeKind::Struct(_)
                        | HirNodeKind::Enum(_)
                        | HirNodeKind::Component(_)
                ) {
                    return Some(qualified);
                }
            }
        }
        let top = NodeId::new(name);
        if let Some(node) = self.module.get(&top) {
            if matches!(
                node.kind,
                HirNodeKind::Type(_)
                    | HirNodeKind::Struct(_)
                    | HirNodeKind::Enum(_)
                    | HirNodeKind::Component(_)
            ) {
                return Some(top);
            }
        }
        None
    }

    fn resolve_struct_path(&self, caller_mod: Option<&str>, path: &[String]) -> Option<NodeId> {
        let candidate = if path.len() == 1 {
            self.resolve_nominal_type_id(caller_mod, &path[0])?
        } else {
            NodeId::new(path.join("::"))
        };
        let node = self.module.get(&candidate)?;
        match &node.kind {
            HirNodeKind::Struct(_) => Some(candidate),
            HirNodeKind::Type(t) if matches!(t.base_type, BaseType::Struct(_)) => Some(candidate),
            HirNodeKind::Type(t) => {
                if let BaseType::Named(base) = &t.base_type {
                    self.resolve_struct_path(node.hot_module.as_deref(), std::slice::from_ref(base))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn resolve_enum_path(&self, caller_mod: Option<&str>, enum_path: &[String]) -> Option<NodeId> {
        let candidate = if enum_path.len() == 1 {
            self.resolve_nominal_type_id(caller_mod, &enum_path[0])?
        } else {
            NodeId::new(enum_path.join("::"))
        };
        let node = self.module.get(&candidate)?;
        match &node.kind {
            HirNodeKind::Enum(_) => Some(candidate),
            _ => None,
        }
    }

    fn resolve_type_expr(&self, caller_mod: Option<&str>, ty: &TypeExpr) -> Ty {
        let mut visited = BTreeSet::new();
        self.resolve_type_expr_inner(caller_mod, ty, &mut visited)
    }

    fn resolve_type_expr_inner(
        &self,
        caller_mod: Option<&str>,
        ty: &TypeExpr,
        visited: &mut BTreeSet<NodeId>,
    ) -> Ty {
        if let Some(elem) = ty.slice_elem() {
            let inner = self.resolve_type_expr_inner(caller_mod, elem, visited);
            return Ty::Slice(Box::new(inner));
        }
        if ty.name == "Option" {
            return if ty.type_args.len() == 1 {
                let inner = self.resolve_type_expr_inner(caller_mod, &ty.type_args[0], visited);
                Ty::Option(Box::new(inner))
            } else {
                Ty::Unknown
            };
        }
        if ty.name == "Result" {
            return if ty.type_args.len() == 2 {
                let ok = self.resolve_type_expr_inner(caller_mod, &ty.type_args[0], visited);
                let err = self.resolve_type_expr_inner(caller_mod, &ty.type_args[1], visited);
                Ty::Result(Box::new(ok), Box::new(err))
            } else {
                Ty::Unknown
            };
        }
        self.resolve_type_name_inner(caller_mod, &ty.name, visited)
    }

    fn resolve_type_name_inner(
        &self,
        caller_mod: Option<&str>,
        name: &str,
        visited: &mut BTreeSet<NodeId>,
    ) -> Ty {
        match name {
            "i8" => {
                return Ty::Int {
                    signed: true,
                    bits: 8,
                }
            }
            "i16" => {
                return Ty::Int {
                    signed: true,
                    bits: 16,
                }
            }
            "i32" => {
                return Ty::Int {
                    signed: true,
                    bits: 32,
                }
            }
            "i64" | "isize" => {
                return Ty::Int {
                    signed: true,
                    bits: 64,
                }
            }
            "i128" => {
                return Ty::Int {
                    signed: true,
                    bits: 128,
                }
            }
            "u8" => {
                return Ty::Int {
                    signed: false,
                    bits: 8,
                }
            }
            "u16" => {
                return Ty::Int {
                    signed: false,
                    bits: 16,
                }
            }
            "u32" => {
                return Ty::Int {
                    signed: false,
                    bits: 32,
                }
            }
            "u64" | "usize" => {
                return Ty::Int {
                    signed: false,
                    bits: 64,
                }
            }
            "u128" => {
                return Ty::Int {
                    signed: false,
                    bits: 128,
                }
            }
            "f32" => return Ty::Float(32),
            "f64" => return Ty::Float(64),
            "bool" => return Ty::Bool,
            "str" => return Ty::Str,
            "String" => return Ty::String,
            "Arena" => return Ty::Arena,
            _ => {}
        }

        if let Some(id) = self.resolve_nominal_type_id(caller_mod, name) {
            if self.cyclic_nodes.contains(&id) || !visited.insert(id.clone()) {
                return Ty::Unknown;
            }
            let node = self.module.get(&id).unwrap();
            let res = match &node.kind {
                HirNodeKind::Struct(_) => Ty::Struct(id.clone()),
                HirNodeKind::Enum(_) => Ty::Enum(id.clone()),
                HirNodeKind::Component(_) => Ty::Component(id.clone()),
                HirNodeKind::Type(t) => match &t.base_type {
                    BaseType::Struct(_) => Ty::Struct(id.clone()),
                    BaseType::Named(base) => {
                        self.resolve_type_name_inner(node.hot_module.as_deref(), base, visited)
                    }
                },
                HirNodeKind::Function(_) | HirNodeKind::System(_) => Ty::Unknown,
            };
            visited.remove(&id);
            return res;
        }

        Ty::ImplicitEnum(name.to_string())
    }

    fn struct_fields(&self, struct_id: &NodeId) -> Option<(Option<&'a str>, &'a [Field])> {
        let node = self.module.get(struct_id)?;
        let m = node.hot_module.as_deref();
        match &node.kind {
            HirNodeKind::Struct(s) => Some((m, &s.fields)),
            HirNodeKind::Type(t) => match &t.base_type {
                BaseType::Struct(fields) => Some((m, fields)),
                BaseType::Named(_) => None,
            },
            _ => None,
        }
    }

    fn enum_decl(&self, enum_id: &NodeId) -> Option<(Option<&'a str>, &'a HirEnum)> {
        let node = self.module.get(enum_id)?;
        match &node.kind {
            HirNodeKind::Enum(e) => Some((node.hot_module.as_deref(), e)),
            _ => None,
        }
    }

    fn is_unit_only_enum(&self, enum_id: &NodeId) -> bool {
        self.enum_decl(enum_id)
            .is_some_and(|(_, e)| e.variants.iter().all(|v| v.fields.is_empty()))
    }

    fn check_function(&mut self, node: &HirNode, func: &crate::hir::HirFunction) {
        let caller_mod = node.hot_module.as_deref();
        let mut scope = ScopeStack::new();
        for p in &func.params {
            self.validate_type_expr(&node.id, &p.ty);
            let ty = self.resolve_type_expr(caller_mod, &p.ty);
            let mutable = p.ty.access == Some(AccessMode::Write);
            scope.insert(p.name.clone(), ty, mutable);
        }
        if let Some(rt) = &func.return_type {
            self.validate_type_expr(&node.id, rt);
        }

        let ret_ty = func
            .return_type
            .as_ref()
            .map(|rt| self.resolve_type_expr(caller_mod, rt));

        let mut fctx = FnCheckCtx {
            fn_id: &node.id,
            caller_mod,
            expected_ret: ret_ty.as_ref(),
            system_query: None,
            in_contract: false,
        };

        for c in &func.contracts {
            fctx.in_contract = true;
            self.check_expr(&fctx, &mut scope, &c.expr);
            fctx.in_contract = false;
        }

        self.check_block(&fctx, &mut scope, &func.body);
    }

    fn check_system(&mut self, node: &HirNode, sys: &crate::hir::HirSystem) {
        let caller_mod = node.hot_module.as_deref();
        let mut scope = ScopeStack::new();
        for p in &sys.params {
            self.validate_type_expr(&node.id, &p.ty);
            let ty = self.resolve_type_expr(caller_mod, &p.ty);
            let mutable = p.ty.access == Some(AccessMode::Write);
            scope.insert(p.name.clone(), ty, mutable);
        }

        let mut query_map = BTreeMap::new();
        for q in &sys.query {
            if let Some(comp_id) = self.resolve_nominal_type_id(caller_mod, &q.component) {
                query_map.insert(q.component.clone(), (comp_id, q.access));
            }
        }

        let mut fctx = FnCheckCtx {
            fn_id: &node.id,
            caller_mod,
            expected_ret: None,
            system_query: Some(&query_map),
            in_contract: false,
        };

        for c in &sys.contracts {
            fctx.in_contract = true;
            self.check_expr(&fctx, &mut scope, &c.expr);
            fctx.in_contract = false;
        }

        self.check_block(&fctx, &mut scope, &sys.body);
    }

    fn check_block(
        &mut self,
        fctx: &FnCheckCtx<'_>,
        scope: &mut ScopeStack,
        block: &HirBlock,
    ) -> bool {
        scope.push();
        let mut diverges = false;
        for stmt in &block.stmts {
            if self.check_stmt(fctx, scope, stmt) {
                diverges = true;
            }
        }
        scope.pop();
        diverges
    }

    fn check_stmt(
        &mut self,
        fctx: &FnCheckCtx<'_>,
        scope: &mut ScopeStack,
        stmt: &HirStmt,
    ) -> bool {
        match &stmt.kind {
            HirStmtKind::Let {
                mutable,
                name,
                ty,
                value,
            } => {
                let val_ty = self.check_expr(fctx, scope, value);
                let bound_ty = if let Some(ann) = ty {
                    self.validate_type_expr(fctx.fn_id, ann);
                    let ann_ty = self.resolve_type_expr(fctx.caller_mod, ann);
                    if !self.is_assignable(&ann_ty, &val_ty) {
                        self.emit_e3007(
                            fctx.fn_id,
                            stmt.span.clone(),
                            format!(
                                "Tipo incompatible en 'let {name}': se esperaba '{}', se encontró '{}'",
                                ann_ty.display_name(),
                                val_ty.display_name()
                            ),
                        );
                    }
                    ann_ty
                } else if matches!(val_ty, Ty::Never) {
                    Ty::Unknown
                } else {
                    val_ty
                };
                scope.insert(name.clone(), bound_ty, *mutable);
                false
            }
            HirStmtKind::Assign { target, value } => {
                if matches!(target.kind, HirExprKind::FieldAccess { .. }) {
                    self.check_field_lvalue_mutability(fctx, scope, target, &stmt.span);
                }
                let target_ty = self.check_expr(fctx, scope, target);
                let val_ty = self.check_expr(fctx, scope, value);
                if let HirExprKind::Ident(name) = &target.kind {
                    scope.refine_int_lit(name, &val_ty);
                }
                if !self.is_assignable(&target_ty, &val_ty) {
                    self.emit_e3007(
                        fctx.fn_id,
                        stmt.span.clone(),
                        format!(
                            "Tipo incompatible en asignación: se esperaba '{}', se encontró '{}'",
                            target_ty.display_name(),
                            val_ty.display_name()
                        ),
                    );
                }
                false
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let cond_ty = self.check_expr(fctx, scope, condition);
                if !matches!(cond_ty, Ty::Bool | Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        condition.span.clone(),
                        format!(
                            "La condición de 'if' debe ser 'bool', se encontró '{}'",
                            cond_ty.display_name()
                        ),
                    );
                }
                let d_then = self.check_block(fctx, scope, then_branch);
                let d_else = else_branch
                    .as_ref()
                    .map(|b| self.check_block(fctx, scope, b))
                    .unwrap_or(false);
                d_then && d_else
            }
            HirStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                let cond_ty = self.check_expr(fctx, scope, condition);
                if !matches!(cond_ty, Ty::Bool | Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        condition.span.clone(),
                        format!(
                            "La condición de 'while' debe ser 'bool', se encontró '{}'",
                            cond_ty.display_name()
                        ),
                    );
                }
                for inv in invariants {
                    let t = self.check_expr(fctx, scope, inv);
                    if !matches!(t, Ty::Bool | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            inv.span.clone(),
                            format!(
                                "El invariante de bucle debe ser 'bool', se encontró '{}'",
                                t.display_name()
                            ),
                        );
                    }
                }
                if let Some(dec) = decreases {
                    let t = self.check_expr(fctx, scope, dec);
                    if !t.is_integer() && !matches!(t, Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            dec.span.clone(),
                            format!(
                                "La cláusula 'decreases' debe ser entera, se encontró '{}'",
                                t.display_name()
                            ),
                        );
                    }
                }
                self.check_block(fctx, scope, body);
                false
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                invariants,
                decreases,
                body,
            } => {
                let s_ty = self.check_expr(fctx, scope, start);
                let e_ty = self.check_expr(fctx, scope, end);
                if !s_ty.is_integer() && !matches!(s_ty, Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        start.span.clone(),
                        format!(
                            "El inicio del rango 'for' debe ser entero, se encontró '{}'",
                            s_ty.display_name()
                        ),
                    );
                }
                if !e_ty.is_integer() && !matches!(e_ty, Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        end.span.clone(),
                        format!(
                            "El fin del rango 'for' debe ser entero, se encontró '{}'",
                            e_ty.display_name()
                        ),
                    );
                }
                let iter_ty = self
                    .unify_types(&s_ty, &e_ty)
                    .filter(|t| t.is_integer())
                    .unwrap_or(Ty::Int {
                        signed: true,
                        bits: 64,
                    });
                scope.push();
                scope.insert(binding.clone(), iter_ty, false);
                for inv in invariants {
                    let t = self.check_expr(fctx, scope, inv);
                    if !matches!(t, Ty::Bool | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            inv.span.clone(),
                            format!(
                                "El invariante de bucle debe ser 'bool', se encontró '{}'",
                                t.display_name()
                            ),
                        );
                    }
                }
                if let Some(dec) = decreases {
                    let t = self.check_expr(fctx, scope, dec);
                    if !t.is_integer() && !matches!(t, Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            dec.span.clone(),
                            format!(
                                "La cláusula 'decreases' debe ser entera, se encontró '{}'",
                                t.display_name()
                            ),
                        );
                    }
                }
                self.check_block(fctx, scope, body);
                scope.pop();
                false
            }
            HirStmtKind::ParallelFor {
                binding,
                iterable,
                body,
            } => {
                scope.push();
                if iterable == "query" && fctx.system_query.is_some() {
                    scope.insert(binding.clone(), Ty::QueryEntity(fctx.fn_id.clone()), false);
                } else if let Some(info) = scope.lookup(iterable) {
                    match &info.ty {
                        Ty::Slice(elem) => scope.insert(binding.clone(), (**elem).clone(), false),
                        Ty::Unknown => scope.insert(binding.clone(), Ty::Unknown, false),
                        other => {
                            self.emit_e3007(
                                fctx.fn_id,
                                stmt.span.clone(),
                                format!(
                                    "'parallel for' requiere 'query' o slice, se encontró '{}'",
                                    other.display_name()
                                ),
                            );
                            scope.insert(binding.clone(), Ty::Unknown, false);
                        }
                    }
                } else {
                    self.emit_e3007(
                        fctx.fn_id,
                        stmt.span.clone(),
                        format!("Colección desconocida '{iterable}' en 'parallel for'"),
                    );
                    scope.insert(binding.clone(), Ty::Unknown, false);
                }
                self.check_block(fctx, scope, body);
                scope.pop();
                false
            }
            HirStmtKind::Arena {
                name,
                capacity,
                body,
            } => {
                if let Some(cap) = capacity {
                    let cap_ty = self.check_expr(fctx, scope, cap);
                    if !cap_ty.is_integer() && !matches!(cap_ty, Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            cap.span.clone(),
                            format!(
                                "La capacidad de 'arena {name}' debe ser entera, se encontró '{}'",
                                cap_ty.display_name()
                            ),
                        );
                    }
                }
                scope.push();
                scope.insert(name.clone(), Ty::Arena, false);
                let diverges = self.check_block(fctx, scope, body);
                scope.pop();
                diverges
            }
            HirStmtKind::Return(opt_expr) => {
                match (fctx.expected_ret, opt_expr) {
                    (None, None) => {}
                    (None, Some(e)) => {
                        let val_ty = self.check_expr(fctx, scope, e);
                        if !matches!(val_ty, Ty::Unit | Ty::Never | Ty::Unknown) {
                            self.emit_e3007(
                                fctx.fn_id,
                                stmt.span.clone(),
                                format!(
                                    "La función no declara tipo de retorno pero retorna '{}'",
                                    val_ty.display_name()
                                ),
                            );
                        }
                    }
                    (Some(exp), None) => {
                        self.emit_e3007(
                            fctx.fn_id,
                            stmt.span.clone(),
                            format!(
                                "Se esperaba retornar un valor de tipo '{}'",
                                exp.display_name()
                            ),
                        );
                    }
                    (Some(exp), Some(e)) => {
                        let val_ty = self.check_expr(fctx, scope, e);
                        if !self.is_assignable(exp, &val_ty) {
                            self.emit_e3007(
                                fctx.fn_id,
                                stmt.span.clone(),
                                format!(
                                    "Tipo de retorno incompatible: se esperaba '{}', se encontró '{}'",
                                    exp.display_name(),
                                    val_ty.display_name()
                                ),
                            );
                        }
                    }
                }
                true
            }
            HirStmtKind::Expr(expr) => {
                let ty = self.check_expr(fctx, scope, expr);
                matches!(ty, Ty::Never)
            }
        }
    }

    fn check_field_lvalue_mutability(
        &mut self,
        fctx: &FnCheckCtx<'_>,
        scope: &ScopeStack,
        target: &HirExpr,
        assign_span: &Span,
    ) {
        let mut cur = target;
        let mut fields_rev = Vec::new();
        while let HirExprKind::FieldAccess { object, field } = &cur.kind {
            fields_rev.push(field.as_str());
            cur = object;
        }

        // Permitir `arr[i].field = ...` si `arr` es un lvalue mutable.
        while let HirExprKind::Index { object, .. } = &cur.kind {
            cur = object;
        }

        match &cur.kind {
            HirExprKind::Ident(root_name) => {
                let Some(info) = scope.lookup(root_name) else {
                    return; // `check_expr` reportará identificador desconocido si aplica.
                };
                if let Ty::QueryEntity(_) = info.ty {
                    if let (Some(comp_name), Some(qmap)) =
                        (fields_rev.last().copied(), fctx.system_query)
                    {
                        if let Some((_, AccessMode::Read)) = qmap.get(comp_name) {
                            self.emit_e3007(
                                fctx.fn_id,
                                assign_span.clone(),
                                format!(
                                    "No se puede modificar el componente de solo lectura '{comp_name}'"
                                ),
                            );
                        }
                    }
                    return;
                }
                if !info.mutable {
                    self.emit_e3007(
                        fctx.fn_id,
                        assign_span.clone(),
                        format!(
                            "No se puede modificar campo de la vinculación inmutable '{root_name}'"
                        ),
                    );
                }
            }
            _ => {
                self.emit_e3007(
                    fctx.fn_id,
                    assign_span.clone(),
                    "No se puede asignar a un campo de una expresión que no es un lvalue",
                );
            }
        }
    }

    fn check_expr(&mut self, fctx: &FnCheckCtx<'_>, scope: &mut ScopeStack, expr: &HirExpr) -> Ty {
        match &expr.kind {
            HirExprKind::IntLit(_) => Ty::IntLit,
            HirExprKind::FloatLit(_) => Ty::FloatLit,
            HirExprKind::BoolLit(_) => Ty::Bool,
            HirExprKind::StringLit(_) => Ty::Str,
            HirExprKind::Ident(name) => {
                if fctx.in_contract {
                    if name == "result" {
                        return fctx.expected_ret.cloned().unwrap_or(Ty::Unit);
                    }
                    if name == "self" {
                        return Ty::Unknown;
                    }
                }
                if let Some(info) = scope.lookup(name) {
                    return info.ty.clone();
                }
                if name == "query" && fctx.system_query.is_some() {
                    return Ty::QueryEntity(fctx.fn_id.clone());
                }
                if name == "None" {
                    return Ty::Option(Box::new(Ty::Unknown));
                }
                self.emit_e3007(
                    fctx.fn_id,
                    expr.span.clone(),
                    format!("Identificador no declarado '{name}'"),
                );
                Ty::Unknown
            }
            HirExprKind::Path(segs) => {
                if segs.len() >= 2 {
                    let enum_path = &segs[..segs.len() - 1];
                    let variant_name = segs.last().unwrap();
                    if let Some(enum_id) = self.resolve_enum_path(fctx.caller_mod, enum_path) {
                        let Some((_, enum_decl)) = self.enum_decl(&enum_id) else {
                            return Ty::Unknown;
                        };
                        let Some(variant) =
                            enum_decl.variants.iter().find(|v| v.name == *variant_name)
                        else {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "Variante desconocida '{}::{}'",
                                    enum_decl.name, variant_name
                                ),
                            );
                            return Ty::Unknown;
                        };
                        if !variant.fields.is_empty() {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "La variante '{}::{}' requiere {} argumento(s)",
                                    enum_decl.name,
                                    variant_name,
                                    variant.fields.len()
                                ),
                            );
                            return Ty::Unknown;
                        }
                        return Ty::Enum(enum_id);
                    }
                    if segs.as_slice() == ["Option", "None"] {
                        return Ty::Option(Box::new(Ty::Unknown));
                    }
                    if matches!(
                        segs.iter()
                            .map(String::as_str)
                            .collect::<Vec<_>>()
                            .as_slice(),
                        ["Option", "Some"] | ["Result", "Ok"] | ["Result", "Err"]
                    ) {
                        self.emit_e3007(
                            fctx.fn_id,
                            expr.span.clone(),
                            format!("'{}' requiere 1 argumento", segs.join("::")),
                        );
                        return Ty::Unknown;
                    }
                    return Ty::ImplicitEnum(enum_path.join("::"));
                }
                Ty::Unknown
            }
            HirExprKind::Unary { op, expr: inner } => {
                let inner_ty = self.check_expr(fctx, scope, inner);
                match op {
                    UnaryOp::Not => {
                        if !matches!(inner_ty, Ty::Bool | Ty::Unknown) {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "El operador '!' requiere 'bool', se encontró '{}'",
                                    inner_ty.display_name()
                                ),
                            );
                        }
                        Ty::Bool
                    }
                    UnaryOp::Neg => {
                        if !inner_ty.is_numeric() && !matches!(inner_ty, Ty::Unknown) {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "El operador '-' requiere un tipo numérico, se encontró '{}'",
                                    inner_ty.display_name()
                                ),
                            );
                            return Ty::Unknown;
                        }
                        inner_ty
                    }
                }
            }
            HirExprKind::Binary { left, op, right } => {
                let lt = self.check_expr(fctx, scope, left);
                let rt = self.check_expr(fctx, scope, right);
                if matches!(lt, Ty::Unknown) || matches!(rt, Ty::Unknown) {
                    return match op {
                        BinaryOp::Implies
                        | BinaryOp::Or
                        | BinaryOp::And
                        | BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::Lt
                        | BinaryOp::Le
                        | BinaryOp::Gt
                        | BinaryOp::Ge => Ty::Bool,
                        _ => Ty::Unknown,
                    };
                }
                match op {
                    BinaryOp::Implies | BinaryOp::Or | BinaryOp::And => {
                        if !matches!(lt, Ty::Bool) || !matches!(rt, Ty::Bool) {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "El operador lógico requiere operandos 'bool', se encontró '{}' y '{}'",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                            );
                        }
                        Ty::Bool
                    }
                    BinaryOp::Eq | BinaryOp::Ne => {
                        let eq_allowed = match (&lt, &rt) {
                            (Ty::Struct(_), _) | (_, Ty::Struct(_)) => false,
                            (Ty::Slice(_), _) | (_, Ty::Slice(_)) => false,
                            (Ty::Option(_), _) | (_, Ty::Option(_)) => false,
                            (Ty::Result(_, _), _) | (_, Ty::Result(_, _)) => false,
                            (Ty::Arena, _) | (_, Ty::Arena) => false,
                            (Ty::Enum(e1), Ty::Enum(e2)) if e1 == e2 => self.is_unit_only_enum(e1),
                            _ => self.unify_types(&lt, &rt).is_some(),
                        };
                        if !eq_allowed {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "No se puede comparar igualdad entre '{}' y '{}'",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                            );
                        }
                        Ty::Bool
                    }
                    BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                        let ok = lt.is_numeric()
                            && rt.is_numeric()
                            && self.unify_types(&lt, &rt).is_some();
                        if !ok {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "Comparación ordenada inválida entre '{}' y '{}'",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                            );
                        }
                        Ty::Bool
                    }
                    BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Mod => {
                        if matches!(op, BinaryOp::Mod) && (!lt.is_integer() || !rt.is_integer()) {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "El operador '%' requiere enteros, se encontró '{}' y '{}'",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                            );
                            return Ty::Unknown;
                        }
                        if !lt.is_numeric() || !rt.is_numeric() {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "Operación aritmética inválida entre '{}' y '{}'",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                            );
                            return Ty::Unknown;
                        }
                        if let Some(u) = self.unify_types(&lt, &rt) {
                            u
                        } else {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "Tipos numéricos incompatibles '{}' y '{}'",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                            );
                            Ty::Unknown
                        }
                    }
                }
            }
            HirExprKind::Call { callee, args } => self.check_call(fctx, scope, expr, callee, args),
            HirExprKind::FieldAccess { object, field } => {
                let obj_ty = self.check_expr(fctx, scope, object);
                match obj_ty {
                    Ty::Unknown => Ty::Unknown,
                    Ty::Struct(struct_id) => {
                        let Some((mod_opt, fields)) = self.struct_fields(&struct_id) else {
                            return Ty::Unknown;
                        };
                        let Some(f) = fields.iter().find(|f| f.name == *field) else {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!("Campo desconocido '{field}' en struct '{struct_id}'"),
                            );
                            return Ty::Unknown;
                        };
                        self.resolve_type_expr(mod_opt, &f.ty)
                    }
                    Ty::QueryEntity(_) => {
                        let Some(qmap) = fctx.system_query else {
                            return Ty::Unknown;
                        };
                        let Some((comp_id, access)) = qmap.get(field) else {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!("El componente '{field}' no forma parte de 'query'"),
                            );
                            return Ty::Unknown;
                        };
                        Ty::ComponentAccess {
                            comp_id: comp_id.clone(),
                            writable: *access == AccessMode::Write,
                        }
                    }
                    Ty::ComponentAccess { comp_id, .. } | Ty::Component(comp_id) => {
                        let Some(node) = self.module.get(&comp_id) else {
                            return Ty::Unknown;
                        };
                        let HirNodeKind::Component(comp) = &node.kind else {
                            return Ty::Unknown;
                        };
                        let Some(f) = comp.fields.iter().find(|f| f.name == *field) else {
                            self.emit_e3007(
                                fctx.fn_id,
                                expr.span.clone(),
                                format!(
                                    "Campo desconocido '{field}' en componente '{}'",
                                    comp.name
                                ),
                            );
                            return Ty::Unknown;
                        };
                        self.resolve_type_expr(node.hot_module.as_deref(), &f.ty)
                    }
                    other => {
                        self.emit_e3007(
                            fctx.fn_id,
                            expr.span.clone(),
                            format!(
                                "No se puede acceder al campo '.{field}' sobre tipo '{}'",
                                other.display_name()
                            ),
                        );
                        Ty::Unknown
                    }
                }
            }
            HirExprKind::ArrayLit(elems) => {
                if elems.is_empty() {
                    return Ty::Slice(Box::new(Ty::Unknown));
                }
                let mut elem_ty = self.check_expr(fctx, scope, &elems[0]);
                for el in &elems[1..] {
                    let t = self.check_expr(fctx, scope, el);
                    if let Some(u) = self.unify_types(&elem_ty, &t) {
                        elem_ty = u;
                    } else if !matches!(elem_ty, Ty::Unknown) && !matches!(t, Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            el.span.clone(),
                            format!(
                                "Elemento incompatible en literal de array: se esperaba '{}', se encontró '{}'",
                                elem_ty.display_name(),
                                t.display_name()
                            ),
                        );
                    }
                }
                Ty::Slice(Box::new(elem_ty))
            }
            HirExprKind::Index { object, index } => {
                let obj_ty = self.check_expr(fctx, scope, object);
                let idx_ty = self.check_expr(fctx, scope, index);
                if !idx_ty.is_integer() && !matches!(idx_ty, Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        index.span.clone(),
                        format!(
                            "El índice de array debe ser entero, se encontró '{}'",
                            idx_ty.display_name()
                        ),
                    );
                }
                match obj_ty {
                    Ty::Slice(elem) => *elem,
                    Ty::Unknown => Ty::Unknown,
                    other => {
                        self.emit_e3007(
                            fctx.fn_id,
                            expr.span.clone(),
                            format!("No se puede indexar el tipo '{}'", other.display_name()),
                        );
                        Ty::Unknown
                    }
                }
            }
            HirExprKind::Range { start, end } => {
                let s = self.check_expr(fctx, scope, start);
                let e = self.check_expr(fctx, scope, end);
                if !s.is_integer() && !matches!(s, Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        start.span.clone(),
                        format!(
                            "Inicio de rango debe ser entero, se encontró '{}'",
                            s.display_name()
                        ),
                    );
                }
                if !e.is_integer() && !matches!(e, Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        end.span.clone(),
                        format!(
                            "Fin de rango debe ser entero, se encontró '{}'",
                            e.display_name()
                        ),
                    );
                }
                Ty::Unknown
            }
            HirExprKind::Quantifier {
                binding,
                domain,
                body,
                ..
            } => {
                let dom_ty = self.check_expr(fctx, scope, domain);
                let bound_ty = match dom_ty {
                    Ty::QueryEntity(sys_id) => Ty::QueryEntity(sys_id),
                    _ => Ty::Int {
                        signed: true,
                        bits: 64,
                    },
                };
                scope.push();
                scope.insert(binding.clone(), bound_ty, false);
                let body_ty = self.check_expr(fctx, scope, body);
                scope.pop();
                if !matches!(body_ty, Ty::Bool | Ty::Unknown) {
                    self.emit_e3007(
                        fctx.fn_id,
                        body.span.clone(),
                        format!(
                            "El cuerpo del cuantificador debe ser 'bool', se encontró '{}'",
                            body_ty.display_name()
                        ),
                    );
                }
                Ty::Bool
            }
            HirExprKind::StructLit { path, fields } => {
                let Some(struct_id) = self.resolve_struct_path(fctx.caller_mod, path) else {
                    for f in fields {
                        self.check_expr(fctx, scope, &f.value);
                    }
                    self.emit_e3007(
                        fctx.fn_id,
                        expr.span.clone(),
                        format!("Tipo struct desconocido '{}'", path.join("::")),
                    );
                    return Ty::Unknown;
                };

                let Some((struct_mod, decl_fields)) = self.struct_fields(&struct_id) else {
                    return Ty::Unknown;
                };
                let decl_map: BTreeMap<String, Ty> = decl_fields
                    .iter()
                    .map(|f| (f.name.clone(), self.resolve_type_expr(struct_mod, &f.ty)))
                    .collect();

                let mut seen = BTreeSet::new();
                for lit_field in fields {
                    let val_ty = self.check_expr(fctx, scope, &lit_field.value);
                    if !seen.insert(lit_field.name.clone()) {
                        self.emit_e3007(
                            fctx.fn_id,
                            lit_field.span.clone(),
                            format!(
                                "Campo duplicado '{}' en literal '{}'",
                                lit_field.name, struct_id
                            ),
                        );
                        continue;
                    }
                    let Some(expected_ty) = decl_map.get(&lit_field.name) else {
                        self.emit_e3007(
                            fctx.fn_id,
                            lit_field.span.clone(),
                            format!(
                                "Campo desconocido '{}' en literal '{}'",
                                lit_field.name, struct_id
                            ),
                        );
                        continue;
                    };
                    if !self.is_assignable(expected_ty, &val_ty) {
                        self.emit_e3007(
                            fctx.fn_id,
                            lit_field.span.clone(),
                            format!(
                                "Tipo incompatible para campo '{}.{}': se esperaba '{}', se encontró '{}'",
                                struct_id,
                                lit_field.name,
                                expected_ty.display_name(),
                                val_ty.display_name()
                            ),
                        );
                    }
                }

                for decl_field in decl_fields {
                    if !seen.contains(&decl_field.name) {
                        self.emit_e3007(
                            fctx.fn_id,
                            expr.span.clone(),
                            format!(
                                "Falta el campo '{}' en literal de struct '{}'",
                                decl_field.name, struct_id
                            ),
                        );
                    }
                }

                Ty::Struct(struct_id)
            }
            HirExprKind::Match { scrutinee, arms } => {
                self.check_match(fctx, scope, expr, scrutinee, arms)
            }
            HirExprKind::Try { expr: inner } => self.check_try(fctx, scope, expr, inner),
        }
    }

    fn check_try(
        &mut self,
        fctx: &FnCheckCtx<'_>,
        scope: &mut ScopeStack,
        try_expr: &HirExpr,
        inner: &HirExpr,
    ) -> Ty {
        let inner_ty = self.check_expr(fctx, scope, inner);
        if fctx.in_contract {
            self.emit_e3009(
                fctx.fn_id,
                try_expr.span.clone(),
                "El operador '?' no está permitido dentro de cláusulas de contrato",
            );
            return Ty::Unknown;
        }
        let Some(ret_ty) = fctx.expected_ret else {
            self.emit_e3009(
                fctx.fn_id,
                try_expr.span.clone(),
                "El operador '?' requiere una función con tipo de retorno 'Option' o 'Result'",
            );
            return Ty::Unknown;
        };
        match &inner_ty {
            Ty::Unknown => Ty::Unknown,
            Ty::Option(ok_ty) => {
                if !matches!(ret_ty, Ty::Option(_) | Ty::Unknown) {
                    self.emit_e3009(
                        fctx.fn_id,
                        try_expr.span.clone(),
                        format!(
                            "El operador '?' sobre '{}' es incompatible con el tipo de retorno '{}'",
                            inner_ty.display_name(),
                            ret_ty.display_name()
                        ),
                    );
                }
                (**ok_ty).clone()
            }
            Ty::Result(ok_ty, err_ty) => {
                match ret_ty {
                    Ty::Result(_, ret_err) => {
                        if !self.same_error_type(err_ty, ret_err) {
                            self.emit_e3009(
                                fctx.fn_id,
                                try_expr.span.clone(),
                                format!(
                                    "Tipo de error incompatible en operador '?': se encontró '{}', la función retorna '{}'",
                                    err_ty.display_name(),
                                    ret_err.display_name()
                                ),
                            );
                        }
                    }
                    Ty::Unknown => {}
                    _ => {
                        self.emit_e3009(
                            fctx.fn_id,
                            try_expr.span.clone(),
                            format!(
                                "El operador '?' sobre '{}' es incompatible con el tipo de retorno '{}'",
                                inner_ty.display_name(),
                                ret_ty.display_name()
                            ),
                        );
                    }
                }
                (**ok_ty).clone()
            }
            other => {
                self.emit_e3009(
                    fctx.fn_id,
                    try_expr.span.clone(),
                    format!(
                        "El operador '?' requiere un operando 'Option' o 'Result', se encontró '{}'",
                        other.display_name()
                    ),
                );
                Ty::Unknown
            }
        }
    }

    fn check_call(
        &mut self,
        fctx: &FnCheckCtx<'_>,
        scope: &mut ScopeStack,
        call_expr: &HirExpr,
        callee: &HirExpr,
        args: &[HirExpr],
    ) -> Ty {
        // 1. Funciones declaradas en el módulo (resuelve también shadowing de builtins).
        if let Some(target_id) = resolve_callee(self.module, fctx.caller_mod, callee) {
            let arg_tys: Vec<Ty> = args
                .iter()
                .map(|a| self.check_expr(fctx, scope, a))
                .collect();
            let Some(target_node) = self.module.get(&target_id) else {
                return Ty::Unknown;
            };
            let HirNodeKind::Function(callee_fn) = &target_node.kind else {
                self.emit_e3007(
                    fctx.fn_id,
                    call_expr.span.clone(),
                    format!("'{target_id}' no es una función invocable"),
                );
                return Ty::Unknown;
            };
            if arg_tys.len() != callee_fn.params.len() {
                self.emit_e3007(
                    fctx.fn_id,
                    call_expr.span.clone(),
                    format!(
                        "Aridad incorrecta al llamar a '{target_id}': se esperaban {} argumento(s), se encontraron {}",
                        callee_fn.params.len(),
                        arg_tys.len()
                    ),
                );
            } else {
                let target_mod = target_node.hot_module.as_deref();
                for (param, (arg_expr, arg_ty)) in
                    callee_fn.params.iter().zip(args.iter().zip(arg_tys.iter()))
                {
                    let expected = self.resolve_type_expr(target_mod, &param.ty);
                    if !self.is_assignable(&expected, arg_ty) {
                        self.emit_e3007(
                            fctx.fn_id,
                            arg_expr.span.clone(),
                            format!(
                                "Argumento incompatible para '{}': se esperaba '{}', se encontró '{}'",
                                param.name,
                                expected.display_name(),
                                arg_ty.display_name()
                            ),
                        );
                    }
                }
            }
            return callee_fn
                .return_type
                .as_ref()
                .map(|rt| self.resolve_type_expr(target_node.hot_module.as_deref(), rt))
                .unwrap_or(Ty::Unit);
        }

        // 2. Constructores de variantes de enum `Enum::Variant(args...)`.
        if let HirExprKind::Path(segs) = &callee.kind {
            if segs.len() >= 2 {
                let enum_path = &segs[..segs.len() - 1];
                let variant_name = segs.last().unwrap();
                if let Some(enum_id) = self.resolve_enum_path(fctx.caller_mod, enum_path) {
                    let arg_tys: Vec<Ty> = args
                        .iter()
                        .map(|a| self.check_expr(fctx, scope, a))
                        .collect();
                    let Some((enum_mod, enum_decl)) = self.enum_decl(&enum_id) else {
                        return Ty::Unknown;
                    };
                    let Some(variant) = enum_decl.variants.iter().find(|v| v.name == *variant_name)
                    else {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!(
                                "Variante desconocida '{}::{}'",
                                enum_decl.name, variant_name
                            ),
                        );
                        return Ty::Unknown;
                    };
                    if arg_tys.len() != variant.fields.len() {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!(
                                "Aridad incorrecta en '{}::{}': se esperaban {} argumento(s), se encontraron {}",
                                enum_decl.name,
                                variant_name,
                                variant.fields.len(),
                                arg_tys.len()
                            ),
                        );
                        return Ty::Enum(enum_id);
                    }
                    for (i, ((fty, arg_expr), arg_ty)) in variant
                        .fields
                        .iter()
                        .zip(args.iter())
                        .zip(arg_tys.iter())
                        .enumerate()
                    {
                        let expected = self.resolve_type_expr(enum_mod, fty);
                        if !self.is_assignable(&expected, arg_ty) {
                            self.emit_e3007(
                                fctx.fn_id,
                                arg_expr.span.clone(),
                                format!(
                                    "Argumento {} incompatible en '{}::{}': se esperaba '{}', se encontró '{}'",
                                    i,
                                    enum_decl.name,
                                    variant_name,
                                    expected.display_name(),
                                    arg_ty.display_name()
                                ),
                            );
                        }
                    }
                    return Ty::Enum(enum_id);
                }
                let path_strs: Vec<&str> = segs.iter().map(String::as_str).collect();
                match path_strs.as_slice() {
                    ["Option", "Some"] => {
                        let arg_tys: Vec<Ty> = args
                            .iter()
                            .map(|a| self.check_expr(fctx, scope, a))
                            .collect();
                        if arg_tys.len() != 1 {
                            self.emit_e3007(
                                fctx.fn_id,
                                call_expr.span.clone(),
                                format!(
                                    "'Option::Some' espera exactamente 1 argumento, se encontraron {}",
                                    arg_tys.len()
                                ),
                            );
                            return Ty::Option(Box::new(Ty::Unknown));
                        }
                        return Ty::Option(Box::new(arg_tys[0].clone()));
                    }
                    ["Result", "Ok"] => {
                        let arg_tys: Vec<Ty> = args
                            .iter()
                            .map(|a| self.check_expr(fctx, scope, a))
                            .collect();
                        if arg_tys.len() != 1 {
                            self.emit_e3007(
                                fctx.fn_id,
                                call_expr.span.clone(),
                                format!(
                                    "'Result::Ok' espera exactamente 1 argumento, se encontraron {}",
                                    arg_tys.len()
                                ),
                            );
                            return Ty::Result(Box::new(Ty::Unknown), Box::new(Ty::Unknown));
                        }
                        return Ty::Result(Box::new(arg_tys[0].clone()), Box::new(Ty::Unknown));
                    }
                    ["Result", "Err"] => {
                        let arg_tys: Vec<Ty> = args
                            .iter()
                            .map(|a| self.check_expr(fctx, scope, a))
                            .collect();
                        if arg_tys.len() != 1 {
                            self.emit_e3007(
                                fctx.fn_id,
                                call_expr.span.clone(),
                                format!(
                                    "'Result::Err' espera exactamente 1 argumento, se encontraron {}",
                                    arg_tys.len()
                                ),
                            );
                            return Ty::Result(Box::new(Ty::Unknown), Box::new(Ty::Unknown));
                        }
                        return Ty::Result(Box::new(Ty::Unknown), Box::new(arg_tys[0].clone()));
                    }
                    ["Option", "None"] => {
                        for a in args {
                            self.check_expr(fctx, scope, a);
                        }
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'Option::None' no acepta argumentos",
                        );
                        return Ty::Option(Box::new(Ty::Unknown));
                    }
                    _ => {}
                }
            }
        }

        // 3. Builtins estándar y constructores cortos Option/Result.
        let arg_tys: Vec<Ty> = args
            .iter()
            .map(|a| self.check_expr(fctx, scope, a))
            .collect();
        if let HirExprKind::Ident(name) = &callee.kind {
            if scope.lookup(name).is_none() {
                match name.as_str() {
                    "Some" => {
                        if arg_tys.len() != 1 {
                            self.emit_e3007(
                                fctx.fn_id,
                                call_expr.span.clone(),
                                format!(
                                    "'Some' espera exactamente 1 argumento, se encontraron {}",
                                    arg_tys.len()
                                ),
                            );
                            return Ty::Option(Box::new(Ty::Unknown));
                        }
                        return Ty::Option(Box::new(arg_tys[0].clone()));
                    }
                    "Ok" => {
                        if arg_tys.len() != 1 {
                            self.emit_e3007(
                                fctx.fn_id,
                                call_expr.span.clone(),
                                format!(
                                    "'Ok' espera exactamente 1 argumento, se encontraron {}",
                                    arg_tys.len()
                                ),
                            );
                            return Ty::Result(Box::new(Ty::Unknown), Box::new(Ty::Unknown));
                        }
                        return Ty::Result(Box::new(arg_tys[0].clone()), Box::new(Ty::Unknown));
                    }
                    "Err" => {
                        if arg_tys.len() != 1 {
                            self.emit_e3007(
                                fctx.fn_id,
                                call_expr.span.clone(),
                                format!(
                                    "'Err' espera exactamente 1 argumento, se encontraron {}",
                                    arg_tys.len()
                                ),
                            );
                            return Ty::Result(Box::new(Ty::Unknown), Box::new(Ty::Unknown));
                        }
                        return Ty::Result(Box::new(Ty::Unknown), Box::new(arg_tys[0].clone()));
                    }
                    "None" => {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'None' no acepta argumentos",
                        );
                        return Ty::Option(Box::new(Ty::Unknown));
                    }
                    _ => {}
                }
            }
            match name.as_str() {
                "len" => {
                    if arg_tys.len() != 1 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'len' espera exactamente 1 argumento",
                        );
                    } else if !matches!(arg_tys[0], Ty::Slice(_) | Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "'len' requiere slice o 'str', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    return Ty::Int {
                        signed: true,
                        bits: 64,
                    };
                }
                "max" | "min" => {
                    if arg_tys.len() != 2 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!("'{name}' espera exactamente 2 argumentos"),
                        );
                        return Ty::Unknown;
                    }
                    if matches!(arg_tys[0], Ty::Unknown) || matches!(arg_tys[1], Ty::Unknown) {
                        return Ty::Unknown;
                    }
                    if !arg_tys[0].is_numeric() || !arg_tys[1].is_numeric() {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!(
                                "'{name}' requiere operandos numéricos, se encontró '{}' y '{}'",
                                arg_tys[0].display_name(),
                                arg_tys[1].display_name()
                            ),
                        );
                        return Ty::Unknown;
                    }
                    if let Some(u) = self.unify_types(&arg_tys[0], &arg_tys[1]) {
                        return u;
                    }
                    self.emit_e3007(
                        fctx.fn_id,
                        call_expr.span.clone(),
                        format!(
                            "Argumentos incompatibles en '{name}': '{}' y '{}'",
                            arg_tys[0].display_name(),
                            arg_tys[1].display_name()
                        ),
                    );
                    return Ty::Unknown;
                }
                "abs" => {
                    if arg_tys.len() != 1 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'abs' espera exactamente 1 argumento",
                        );
                        return Ty::Unknown;
                    }
                    if !arg_tys[0].is_numeric() && !matches!(arg_tys[0], Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "'abs' requiere un operando numérico, se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                        return Ty::Unknown;
                    }
                    return arg_tys[0].clone();
                }
                "print_int" | "println_int" => {
                    if arg_tys.len() != 1 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!("'{name}' espera 1 argumento entero"),
                        );
                    } else if !arg_tys[0].is_integer() && !matches!(arg_tys[0], Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "'{name}' requiere un entero, se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    return Ty::Unit;
                }
                "print_str" => {
                    if arg_tys.len() != 1 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'print_str' espera 1 argumento 'str'",
                        );
                    } else if !matches!(arg_tys[0], Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "'print_str' requiere 'str', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    return Ty::Unit;
                }
                "println" => {
                    if arg_tys.len() > 1 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'println' espera 0 o 1 argumento 'str'",
                        );
                    } else if arg_tys.len() == 1 && !matches!(arg_tys[0], Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "'println' requiere 'str', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    return Ty::Unit;
                }
                "arena_alloc_array" => {
                    if arg_tys.len() != 3 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!(
                                "'arena_alloc_array' espera exactamente 3 argumentos (arena, len, init), se encontraron {}",
                                arg_tys.len()
                            ),
                        );
                        return Ty::Slice(Box::new(Ty::Unknown));
                    }
                    if !matches!(arg_tys[0], Ty::Arena | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "El primer argumento de 'arena_alloc_array' debe ser 'Arena', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    if !arg_tys[1].is_integer() && !matches!(arg_tys[1], Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[1].span.clone(),
                            format!(
                                "La longitud en 'arena_alloc_array' debe ser entera, se encontró '{}'",
                                arg_tys[1].display_name()
                            ),
                        );
                    }
                    let elem_ty = match &arg_tys[2] {
                        Ty::IntLit => Ty::Int {
                            signed: true,
                            bits: 64,
                        },
                        Ty::FloatLit => Ty::Float(64),
                        other => other.clone(),
                    };
                    return Ty::Slice(Box::new(elem_ty));
                }
                "arena_clone_str" => {
                    if arg_tys.len() != 2 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!(
                                "'arena_clone_str' espera exactamente 2 argumentos (arena, s), se encontraron {}",
                                arg_tys.len()
                            ),
                        );
                        return Ty::Str;
                    }
                    if !matches!(arg_tys[0], Ty::Arena | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "El primer argumento de 'arena_clone_str' debe ser 'Arena', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    if !matches!(arg_tys[1], Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[1].span.clone(),
                            format!(
                                "El segundo argumento de 'arena_clone_str' debe ser 'str', se encontró '{}'",
                                arg_tys[1].display_name()
                            ),
                        );
                    }
                    return Ty::Str;
                }
                "arena_concat_str" => {
                    if arg_tys.len() != 3 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!(
                                "'arena_concat_str' espera exactamente 3 argumentos (arena, s1, s2), se encontraron {}",
                                arg_tys.len()
                            ),
                        );
                        return Ty::Str;
                    }
                    if !matches!(arg_tys[0], Ty::Arena | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "El primer argumento de 'arena_concat_str' debe ser 'Arena', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    if !matches!(arg_tys[1], Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[1].span.clone(),
                            format!(
                                "El segundo argumento de 'arena_concat_str' debe ser 'str', se encontró '{}'",
                                arg_tys[1].display_name()
                            ),
                        );
                    }
                    if !matches!(arg_tys[2], Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[2].span.clone(),
                            format!(
                                "El tercer argumento de 'arena_concat_str' debe ser 'str', se encontró '{}'",
                                arg_tys[2].display_name()
                            ),
                        );
                    }
                    return Ty::Str;
                }
                "str_len" => {
                    if arg_tys.len() != 1 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            "'str_len' espera exactamente 1 argumento 'str'",
                        );
                    } else if !matches!(arg_tys[0], Ty::Str | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            args[0].span.clone(),
                            format!(
                                "'str_len' requiere 'str', se encontró '{}'",
                                arg_tys[0].display_name()
                            ),
                        );
                    }
                    return Ty::Int {
                        signed: true,
                        bits: 64,
                    };
                }
                "str_eq" | "str_starts_with" => {
                    if arg_tys.len() != 2 {
                        self.emit_e3007(
                            fctx.fn_id,
                            call_expr.span.clone(),
                            format!("'{name}' espera exactamente 2 argumentos 'str'"),
                        );
                    } else {
                        for (idx, (arg_expr, arg_ty)) in args.iter().zip(arg_tys.iter()).enumerate()
                        {
                            if !matches!(arg_ty, Ty::Str | Ty::Unknown) {
                                self.emit_e3007(
                                    fctx.fn_id,
                                    arg_expr.span.clone(),
                                    format!(
                                        "El argumento {} de '{name}' debe ser 'str', se encontró '{}'",
                                        idx + 1,
                                        arg_ty.display_name()
                                    ),
                                );
                            }
                        }
                    }
                    return Ty::Bool;
                }
                _ => {}
            }
        }

        self.emit_e3007(
            fctx.fn_id,
            call_expr.span.clone(),
            "Llamada a función o constructor desconocido",
        );
        Ty::Unknown
    }

    fn check_match(
        &mut self,
        fctx: &FnCheckCtx<'_>,
        scope: &mut ScopeStack,
        match_expr: &HirExpr,
        scrutinee: &HirExpr,
        arms: &[crate::hir::HirMatchArm],
    ) -> Ty {
        let scrut_ty = self.check_expr(fctx, scope, scrutinee);
        let scrut_matchable = matches!(
            scrut_ty,
            Ty::Enum(_)
                | Ty::Option(_)
                | Ty::Result(_, _)
                | Ty::Bool
                | Ty::Int { .. }
                | Ty::IntLit
                | Ty::Unknown
        );
        if !scrut_matchable {
            self.emit_e3007(
                fctx.fn_id,
                scrutinee.span.clone(),
                format!(
                    "No se puede hacer 'match' sobre el tipo '{}'",
                    scrut_ty.display_name()
                ),
            );
        }

        let mut has_wildcard = false;
        let mut covered_variants = BTreeSet::new();
        let mut covered_true = false;
        let mut covered_false = false;

        let mut arm_types: Vec<Ty> = Vec::new();

        for arm in arms {
            scope.push();
            match &arm.pattern.kind {
                PatternKind::Wildcard => {
                    has_wildcard = true;
                }
                PatternKind::BoolLit(b) => {
                    if !matches!(scrut_ty, Ty::Bool | Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            arm.pattern.span.clone(),
                            format!(
                                "Patrón booleano incompatible con escrutador de tipo '{}'",
                                scrut_ty.display_name()
                            ),
                        );
                    } else if *b {
                        covered_true = true;
                    } else {
                        covered_false = true;
                    }
                }
                PatternKind::IntLit(_) => {
                    if !scrut_ty.is_integer() && !matches!(scrut_ty, Ty::Unknown) {
                        self.emit_e3007(
                            fctx.fn_id,
                            arm.pattern.span.clone(),
                            format!(
                                "Patrón entero incompatible con escrutador de tipo '{}'",
                                scrut_ty.display_name()
                            ),
                        );
                    }
                }
                PatternKind::Variant { path, bindings } => {
                    let path_strs: Vec<&str> = path.iter().map(String::as_str).collect();
                    match &scrut_ty {
                        Ty::Option(inner_ty) => match path_strs.as_slice() {
                            ["Some"] | ["Option", "Some"] => {
                                if bindings.len() != 1 {
                                    self.emit_e3007(
                                        fctx.fn_id,
                                        arm.pattern.span.clone(),
                                        format!(
                                            "Aridad incorrecta en patrón 'Option::Some': se esperaba 1 binding, se encontraron {}",
                                            bindings.len()
                                        ),
                                    );
                                } else {
                                    if let PatternBindingKind::Ident(b_name) = &bindings[0].kind {
                                        scope.insert(b_name.clone(), (**inner_ty).clone(), false);
                                    }
                                    covered_variants.insert("Some".to_string());
                                }
                            }
                            ["None"] | ["Option", "None"] => {
                                if !bindings.is_empty() {
                                    self.emit_e3007(
                                        fctx.fn_id,
                                        arm.pattern.span.clone(),
                                        format!(
                                            "Aridad incorrecta en patrón 'Option::None': se esperaban 0 bindings, se encontraron {}",
                                            bindings.len()
                                        ),
                                    );
                                } else {
                                    covered_variants.insert("None".to_string());
                                }
                            }
                            _ => {
                                self.emit_e3007(
                                    fctx.fn_id,
                                    arm.pattern.span.clone(),
                                    format!(
                                        "La variante '{}' no pertenece a 'Option'",
                                        path.join("::")
                                    ),
                                );
                            }
                        },
                        Ty::Result(ok_ty, err_ty) => match path_strs.as_slice() {
                            ["Ok"] | ["Result", "Ok"] => {
                                if bindings.len() != 1 {
                                    self.emit_e3007(
                                        fctx.fn_id,
                                        arm.pattern.span.clone(),
                                        format!(
                                            "Aridad incorrecta en patrón 'Result::Ok': se esperaba 1 binding, se encontraron {}",
                                            bindings.len()
                                        ),
                                    );
                                } else {
                                    if let PatternBindingKind::Ident(b_name) = &bindings[0].kind {
                                        scope.insert(b_name.clone(), (**ok_ty).clone(), false);
                                    }
                                    covered_variants.insert("Ok".to_string());
                                }
                            }
                            ["Err"] | ["Result", "Err"] => {
                                if bindings.len() != 1 {
                                    self.emit_e3007(
                                        fctx.fn_id,
                                        arm.pattern.span.clone(),
                                        format!(
                                            "Aridad incorrecta en patrón 'Result::Err': se esperaba 1 binding, se encontraron {}",
                                            bindings.len()
                                        ),
                                    );
                                } else {
                                    if let PatternBindingKind::Ident(b_name) = &bindings[0].kind {
                                        scope.insert(b_name.clone(), (**err_ty).clone(), false);
                                    }
                                    covered_variants.insert("Err".to_string());
                                }
                            }
                            _ => {
                                self.emit_e3007(
                                    fctx.fn_id,
                                    arm.pattern.span.clone(),
                                    format!(
                                        "La variante '{}' no pertenece a 'Result'",
                                        path.join("::")
                                    ),
                                );
                            }
                        },
                        Ty::Enum(expected_enum_id) => {
                            if path.len() < 2 {
                                self.emit_e3007(
                                    fctx.fn_id,
                                    arm.pattern.span.clone(),
                                    format!(
                                        "Patrón de variante '{}' incompatible con enum '{}'",
                                        path.join("::"),
                                        expected_enum_id
                                    ),
                                );
                            } else {
                                let enum_path = &path[..path.len() - 1];
                                let variant_name = path.last().unwrap();
                                let pat_enum_id =
                                    self.resolve_enum_path(fctx.caller_mod, enum_path);
                                if pat_enum_id.as_ref() != Some(expected_enum_id) {
                                    self.emit_e3007(
                                        fctx.fn_id,
                                        arm.pattern.span.clone(),
                                        format!(
                                            "La variante '{}' no pertenece al enum '{}'",
                                            path.join("::"),
                                            expected_enum_id
                                        ),
                                    );
                                } else if let Some((enum_mod, enum_decl)) =
                                    self.enum_decl(expected_enum_id)
                                {
                                    if let Some(variant) =
                                        enum_decl.variants.iter().find(|v| v.name == *variant_name)
                                    {
                                        if bindings.len() != variant.fields.len() {
                                            self.emit_e3007(
                                                fctx.fn_id,
                                                arm.pattern.span.clone(),
                                                format!(
                                                    "Aridad incorrecta en patrón '{}::{}': se esperaban {} binding(s), se encontraron {}",
                                                    enum_decl.name,
                                                    variant_name,
                                                    variant.fields.len(),
                                                    bindings.len()
                                                ),
                                            );
                                        } else {
                                            let mut seen_bindings = BTreeSet::new();
                                            for (b, fty) in
                                                bindings.iter().zip(variant.fields.iter())
                                            {
                                                if let PatternBindingKind::Ident(b_name) = &b.kind {
                                                    if !seen_bindings.insert(b_name.clone()) {
                                                        self.emit_e3007(
                                                            fctx.fn_id,
                                                            b.span.clone(),
                                                            format!(
                                                                "Nombre de binding duplicado '{b_name}' en patrón"
                                                            ),
                                                        );
                                                    } else {
                                                        let b_ty =
                                                            self.resolve_type_expr(enum_mod, fty);
                                                        scope.insert(b_name.clone(), b_ty, false);
                                                    }
                                                }
                                            }
                                            covered_variants.insert(variant_name.clone());
                                        }
                                    } else {
                                        self.emit_e3007(
                                            fctx.fn_id,
                                            arm.pattern.span.clone(),
                                            format!(
                                                "Variante desconocida '{}::{}'",
                                                enum_decl.name, variant_name
                                            ),
                                        );
                                    }
                                }
                            }
                        }
                        Ty::Unknown => {}
                        other => {
                            self.emit_e3007(
                                fctx.fn_id,
                                arm.pattern.span.clone(),
                                format!(
                                    "Patrón de variante '{}' incompatible con escrutador '{}'",
                                    path.join("::"),
                                    other.display_name()
                                ),
                            );
                        }
                    }
                }
            }

            let arm_ty = match &arm.body {
                HirMatchArmBody::Expr(e) => self.check_expr(fctx, scope, e),
                HirMatchArmBody::Block(b) => {
                    if self.check_block(fctx, scope, b) {
                        Ty::Never
                    } else {
                        Ty::Unit
                    }
                }
            };
            arm_types.push(arm_ty);
            scope.pop();
        }

        // Verificación de exhaustividad (`E3005`).
        if scrut_matchable && !matches!(scrut_ty, Ty::Unknown) && !has_wildcard {
            match &scrut_ty {
                Ty::Enum(enum_id) => {
                    if let Some((_, enum_decl)) = self.enum_decl(enum_id) {
                        let missing: Vec<String> = enum_decl
                            .variants
                            .iter()
                            .filter(|v| !covered_variants.contains(&v.name))
                            .map(|v| format!("{}::{}", enum_decl.name, v.name))
                            .collect();
                        if !missing.is_empty() {
                            self.diagnostics.push(
                                Diagnostic::error(
                                    DiagnosticPhase::Hir,
                                    "E3005",
                                    match_expr.span.clone(),
                                    format!(
                                        "match no exhaustivo sobre '{}': faltan variantes {}",
                                        enum_decl.name,
                                        missing.join(", ")
                                    ),
                                )
                                .with_kind("non_exhaustive_match")
                                .with_node_id(fctx.fn_id.as_str()),
                            );
                        }
                    }
                }
                Ty::Option(_) => {
                    let mut missing = Vec::new();
                    if !covered_variants.contains("Some") {
                        missing.push("Option::Some");
                    }
                    if !covered_variants.contains("None") {
                        missing.push("Option::None");
                    }
                    if !missing.is_empty() {
                        self.diagnostics.push(
                            Diagnostic::error(
                                DiagnosticPhase::Hir,
                                "E3005",
                                match_expr.span.clone(),
                                format!(
                                    "match no exhaustivo sobre 'Option': faltan variantes {}",
                                    missing.join(", ")
                                ),
                            )
                            .with_kind("non_exhaustive_match")
                            .with_node_id(fctx.fn_id.as_str()),
                        );
                    }
                }
                Ty::Result(_, _) => {
                    let mut missing = Vec::new();
                    if !covered_variants.contains("Ok") {
                        missing.push("Result::Ok");
                    }
                    if !covered_variants.contains("Err") {
                        missing.push("Result::Err");
                    }
                    if !missing.is_empty() {
                        self.diagnostics.push(
                            Diagnostic::error(
                                DiagnosticPhase::Hir,
                                "E3005",
                                match_expr.span.clone(),
                                format!(
                                    "match no exhaustivo sobre 'Result': faltan variantes {}",
                                    missing.join(", ")
                                ),
                            )
                            .with_kind("non_exhaustive_match")
                            .with_node_id(fctx.fn_id.as_str()),
                        );
                    }
                }
                Ty::Bool => {
                    let mut missing = Vec::new();
                    if !covered_true {
                        missing.push("true");
                    }
                    if !covered_false {
                        missing.push("false");
                    }
                    if !missing.is_empty() {
                        self.diagnostics.push(
                            Diagnostic::error(
                                DiagnosticPhase::Hir,
                                "E3005",
                                match_expr.span.clone(),
                                format!(
                                    "match no exhaustivo sobre 'bool': falta {}",
                                    missing.join(", ")
                                ),
                            )
                            .with_kind("non_exhaustive_match")
                            .with_node_id(fctx.fn_id.as_str()),
                        );
                    }
                }
                Ty::Int { .. } | Ty::IntLit => {
                    self.diagnostics.push(
                        Diagnostic::error(
                            DiagnosticPhase::Hir,
                            "E3005",
                            match_expr.span.clone(),
                            format!(
                                "match no exhaustivo sobre '{}': falta rama comodín '_'",
                                scrut_ty.display_name()
                            ),
                        )
                        .with_kind("non_exhaustive_match")
                        .with_node_id(fctx.fn_id.as_str()),
                    );
                }
                _ => {}
            }
        }

        // Unificación de tipos entre ramas no divergentes.
        let mut unified: Option<Ty> = None;
        for (arm, arm_ty) in arms.iter().zip(arm_types.iter()) {
            if matches!(arm_ty, Ty::Never) {
                continue;
            }
            match &unified {
                None => unified = Some(arm_ty.clone()),
                Some(prev) => {
                    if let Some(next) = self.unify_types(prev, arm_ty) {
                        unified = Some(next);
                    } else {
                        self.emit_e3007(
                            fctx.fn_id,
                            arm.span.clone(),
                            format!(
                                "Tipo de rama incompatible en 'match': se esperaba '{}', se encontró '{}'",
                                prev.display_name(),
                                arm_ty.display_name()
                            ),
                        );
                    }
                }
            }
        }

        match unified {
            Some(t) => t,
            None => {
                if arms.is_empty() {
                    Ty::Unit
                } else {
                    Ty::Never
                }
            }
        }
    }

    fn is_assignable(&self, expected: &Ty, actual: &Ty) -> bool {
        if matches!(expected, Ty::Unknown) || matches!(actual, Ty::Unknown | Ty::Never) {
            return true;
        }
        match (expected, actual) {
            (Ty::Int { .. }, Ty::IntLit) => true,
            (Ty::IntLit, t) if t.is_integer() => true,
            (
                Ty::Int {
                    signed: s1,
                    bits: b1,
                },
                Ty::Int {
                    signed: s2,
                    bits: b2,
                },
            ) => {
                // Mismo tipo exacto o ampliación segura (conserva tests v0.2.0 u8->u16, i64->i128, u8->i64).
                (s1 == s2 && b2 <= b1) || (!*s2 && *s1 && *b2 < *b1)
            }
            (Ty::Float(_), Ty::FloatLit) => true,
            (Ty::FloatLit, Ty::Float(_)) => true,
            (Ty::Float(b1), Ty::Float(b2)) => b1 == b2,
            (Ty::Bool, Ty::Bool) => true,
            (Ty::Str, Ty::Str) => true,
            (Ty::String, Ty::String) => true,
            (Ty::Arena, Ty::Arena) => true,
            (Ty::Unit, Ty::Unit) => true,
            (Ty::Slice(e1), Ty::Slice(e2)) => self.is_assignable(e1, e2),
            (Ty::Option(e1), Ty::Option(e2)) => self.same_error_type(e1, e2),
            (Ty::Result(ok1, err1), Ty::Result(ok2, err2)) => {
                self.same_error_type(ok1, ok2) && self.same_error_type(err1, err2)
            }
            (Ty::Struct(id1), Ty::Struct(id2)) => id1 == id2,
            (Ty::Enum(id1), Ty::Enum(id2)) => id1 == id2,
            (Ty::ImplicitEnum(n1), Ty::ImplicitEnum(n2)) => n1 == n2,
            (Ty::Component(id1), Ty::Component(id2)) => id1 == id2,
            _ => false,
        }
    }

    fn unify_types(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        if matches!(a, Ty::Unknown) {
            return Some(b.clone());
        }
        if matches!(b, Ty::Unknown) {
            return Some(a.clone());
        }
        if matches!(a, Ty::Never) {
            return Some(b.clone());
        }
        if matches!(b, Ty::Never) {
            return Some(a.clone());
        }
        match (a, b) {
            (Ty::IntLit, Ty::IntLit) => Some(Ty::IntLit),
            (Ty::IntLit, t @ Ty::Int { .. }) | (t @ Ty::Int { .. }, Ty::IntLit) => Some(t.clone()),
            (
                Ty::Int {
                    signed: s1,
                    bits: b1,
                },
                Ty::Int {
                    signed: s2,
                    bits: b2,
                },
            ) => {
                if s1 == s2 {
                    Some(Ty::Int {
                        signed: *s1,
                        bits: (*b1).max(*b2),
                    })
                } else if !*s1 && *s2 && *b1 < *b2 {
                    Some(b.clone())
                } else if *s1 && !*s2 && *b2 < *b1 {
                    Some(a.clone())
                } else {
                    None
                }
            }
            (Ty::FloatLit, Ty::FloatLit) => Some(Ty::FloatLit),
            (Ty::FloatLit, t @ Ty::Float(_)) | (t @ Ty::Float(_), Ty::FloatLit) => Some(t.clone()),
            (Ty::Float(b1), Ty::Float(b2)) if b1 == b2 => Some(Ty::Float(*b1)),
            (Ty::Slice(e1), Ty::Slice(e2)) => {
                let u = self.unify_types(e1, e2)?;
                Some(Ty::Slice(Box::new(u)))
            }
            (Ty::Option(e1), Ty::Option(e2)) => {
                let u = self.unify_exact_or_lit(e1, e2)?;
                Some(Ty::Option(Box::new(u)))
            }
            (Ty::Result(ok1, err1), Ty::Result(ok2, err2)) => {
                let u_ok = self.unify_exact_or_lit(ok1, ok2)?;
                let u_err = self.unify_exact_or_lit(err1, err2)?;
                Some(Ty::Result(Box::new(u_ok), Box::new(u_err)))
            }
            _ if a == b => Some(a.clone()),
            _ => None,
        }
    }

    fn same_error_type(&self, a: &Ty, b: &Ty) -> bool {
        if matches!(a, Ty::Unknown | Ty::Never) || matches!(b, Ty::Unknown | Ty::Never) {
            return true;
        }
        match (a, b) {
            (Ty::IntLit, t) | (t, Ty::IntLit) => t.is_integer(),
            (Ty::FloatLit, t) | (t, Ty::FloatLit) => t.is_float(),
            (Ty::Slice(e1), Ty::Slice(e2)) => self.same_error_type(e1, e2),
            (Ty::Option(e1), Ty::Option(e2)) => self.same_error_type(e1, e2),
            (Ty::Result(ok1, err1), Ty::Result(ok2, err2)) => {
                self.same_error_type(ok1, ok2) && self.same_error_type(err1, err2)
            }
            _ => a == b,
        }
    }

    fn unify_exact_or_lit(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        if matches!(a, Ty::Unknown | Ty::Never) {
            return Some(b.clone());
        }
        if matches!(b, Ty::Unknown | Ty::Never) {
            return Some(a.clone());
        }
        match (a, b) {
            (Ty::IntLit, Ty::IntLit) => Some(Ty::IntLit),
            (Ty::IntLit, t) | (t, Ty::IntLit) if t.is_integer() => Some(t.clone()),
            (Ty::FloatLit, Ty::FloatLit) => Some(Ty::FloatLit),
            (Ty::FloatLit, t) | (t, Ty::FloatLit) if t.is_float() => Some(t.clone()),
            (Ty::Slice(e1), Ty::Slice(e2)) => {
                Some(Ty::Slice(Box::new(self.unify_exact_or_lit(e1, e2)?)))
            }
            (Ty::Option(e1), Ty::Option(e2)) => {
                Some(Ty::Option(Box::new(self.unify_exact_or_lit(e1, e2)?)))
            }
            (Ty::Result(ok1, err1), Ty::Result(ok2, err2)) => Some(Ty::Result(
                Box::new(self.unify_exact_or_lit(ok1, ok2)?),
                Box::new(self.unify_exact_or_lit(err1, err2)?),
            )),
            _ if a == b => Some(a.clone()),
            _ => None,
        }
    }
}

struct FnCheckCtx<'a> {
    fn_id: &'a NodeId,
    caller_mod: Option<&'a str>,
    expected_ret: Option<&'a Ty>,
    system_query: Option<&'a BTreeMap<String, (NodeId, AccessMode)>>,
    in_contract: bool,
}
