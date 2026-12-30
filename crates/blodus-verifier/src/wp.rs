//! Cálculo de Precondición Más Débil (`wp`) según la Sección 3.2 del Blueprint.

use blodus_hir::{HirBlock, HirExprKind, HirStmt, HirStmtKind};

use crate::encode::{encode_expr, CallSite, EncodeCtx, EncodeError};
use crate::term::Term;

/// Modo de manejo de las pre/postcondiciones de llamadas a funciones de usuario.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallMode {
    /// Asume `(pre ∧ post) ⇒ Q` en todas las llamadas (para `ensures`, `E4005`, `E4008`).
    AssumeAll,
    /// Aserta `pre ∧ (post ⇒ Q)` únicamente en la llamada `index` (`E4006`).
    AssertOnly(usize),
}

/// Contexto del cálculo WP para una obligación dada.
pub struct WpCtx {
    /// Fórmula de postcondición aplicada en sentencias `return` (puede referenciar `Var("result")`).
    pub q_ret: Term,
    pub mode: CallMode,
    /// Registro de todas las llamadas encontradas en orden determinista de recorrido.
    pub discovered_calls: Vec<CallSite>,
}

impl WpCtx {
    pub fn new(q_ret: Term, mode: CallMode) -> Self {
        Self {
            q_ret,
            mode,
            discovered_calls: Vec::new(),
        }
    }

    /// Calcula `wp(block, post)` doblando las sentencias desde el final hacia el inicio.
    pub fn wp_block(
        &mut self,
        block: &HirBlock,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        self.wp_stmts(&block.stmts, post, ectx)
    }

    pub fn wp_stmts(
        &mut self,
        stmts: &[HirStmt],
        mut post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        for stmt in stmts.iter().rev() {
            post = self.wp_stmt(stmt, post, ectx)?;
        }
        Ok(post)
    }

    fn wp_stmt(
        &mut self,
        stmt: &HirStmt,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        match &stmt.kind {
            HirStmtKind::Let { name, value, .. } => {
                let (val_term, calls) = encode_expr(value, ectx, true)?;
                let subst = post.substitute(name, &val_term);
                Ok(self.wrap_calls(calls, subst))
            }
            HirStmtKind::Assign { target, value } => {
                let target_name = match &target.kind {
                    HirExprKind::Ident(n) => n.clone(),
                    HirExprKind::FieldAccess { object, field } => {
                        if let HirExprKind::Ident(base) = &object.kind {
                            format!("{base}.{field}")
                        } else {
                            return Err(EncodeError::unsupported(
                                "Asignación a campo anidado no soportada",
                            ));
                        }
                    }
                    _ => {
                        return Err(EncodeError::unsupported(
                            "Destino de asignación no soportado por el verificador",
                        ));
                    }
                };
                let (val_term, calls) = encode_expr(value, ectx, true)?;
                let subst = post.substitute(&target_name, &val_term);
                Ok(self.wrap_calls(calls, subst))
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let (cond_term, calls) = encode_expr(condition, ectx, true)?;
                let wp_then = self.wp_block(then_branch, post.clone(), ectx)?;
                let wp_else = match else_branch {
                    Some(els) => self.wp_block(els, post, ectx)?,
                    None => post,
                };
                let combined = Term::and(
                    Term::implies(cond_term.clone(), wp_then),
                    Term::implies(!cond_term, wp_else),
                );
                Ok(self.wrap_calls(calls, combined))
            }
            HirStmtKind::Return(Some(expr)) => {
                let (ret_term, calls) = encode_expr(expr, ectx, true)?;
                let substituted = self.q_ret.substitute("result", &ret_term);
                Ok(self.wrap_calls(calls, substituted))
            }
            HirStmtKind::Return(None) => Ok(self.q_ret.clone()),
            HirStmtKind::Expr(expr) => {
                let (_, calls) = encode_expr(expr, ectx, true)?;
                Ok(self.wrap_calls(calls, post))
            }
            HirStmtKind::ParallelFor { .. } => Err(EncodeError::unsupported(
                "Sentencia 'parallel for' aún no soportada por el verificador WP",
            )),
        }
    }

    fn wrap_calls(&mut self, calls: Vec<CallSite>, mut q: Term) -> Term {
        for call in calls.into_iter().rev() {
            let assert_here = matches!(self.mode, CallMode::AssertOnly(idx) if idx == call.index);
            q = if assert_here {
                Term::and(call.pre.clone(), Term::implies(call.post.clone(), q))
            } else {
                Term::implies(Term::and(call.pre.clone(), call.post.clone()), q)
            };
            self.discovered_calls.push(call);
        }
        q
    }
}
