//! Receiver types an adapter left to the whole workspace.
//!
//! An adapter lowers one file at a time, so the type of an expression that depends on what
//! another file declares cannot be finished there. It writes the expression down instead
//! ([`uhdiff_hir::hir::receiver_type_binding`]), and every file states the full types of what
//! it declares ([`uhdiff_hir::hir::signature_binding`]). When a receiver chain has no type by
//! the resolver's other means, the adapter evaluates its expression here
//! ([`uhdiff_hir::language::Adapter::finish_type`]) against an oracle over the index: the
//! signature of a member of a workspace type, and the signature of the callable a call site
//! of the file is resolved to. The second is this resolver's own answer for that site
//! ([`crate::calls::sole_certain_target`]), so the type follows the edge the graph shows.
//!
//! Every lookup goes through the dependency-recording accessors of the index: a file whose
//! receiver was typed by another file's signature is resolved again when that signature
//! changes.

use core::cell::Cell;

use uhdiff_hir::hir::{BindingSource, receiver_type_binding, signature_binding};
use uhdiff_hir::ids::FileId;
use uhdiff_hir::language::{CallSignature, FinishedType, Registry, TypeOracle};
use uhdiff_index::{IndexedCall, TypeLookup, Workspace};

use crate::calls::sole_certain_target;
use crate::types::{ResolvedType, classify_type_expr, find_binding_in_scope};

/// How many receiver types may be finished inside one another: the receiver of a call whose
/// own resolution asks for the receiver of an inner call, and so on down a chain.
const MAX_NESTING: u8 = 8;

thread_local! {
    /// Current nesting of [`receiver_type`] on this thread.
    static NESTING: Cell<u8> = const { Cell::new(0) };
}

/// The index, as an adapter finishing a type of `file` sees it.
struct Oracle<'idx> {
    /// The workspace.
    index: &'idx Workspace,
    /// The adapters.
    registry: &'idx Registry,
    /// The file being resolved.
    file: FileId,
}

impl Oracle<'_> {
    /// The one signature text stated under `name` by the file `declared_in`.
    fn stated(&self, declared_in: FileId, name: &str) -> Option<String> {
        let mut found: Option<&str> = None;
        for idx in self.index.globals_named(name)? {
            let Some(binding) = self.index.bindings.get(*idx) else {
                continue;
            };
            if binding.file_id != declared_in {
                continue;
            }
            let BindingSource::ExplicitType { type_name } = &binding.source else {
                return None;
            };
            if found.is_some_and(|text| text != type_name) {
                return None;
            }
            found = Some(type_name);
        }
        found.map(str::to_owned)
    }
}

impl TypeOracle for Oracle<'_> {
    fn member_signature(&mut self, file: u32, ty: &str, member: &str) -> Option<(u32, String)> {
        let scope = FileId(file);
        // An alias is asked what it names: the declaration itself, not what it resolves to.
        let ids = match self.index.lookup_type(scope, ty) {
            TypeLookup::Found(ids) if member == "=" => ids,
            TypeLookup::Found(_)
            | TypeLookup::External { import_path: _ }
            | TypeLookup::NotFound => {
                match classify_type_expr(self.index, self.registry, scope, ty) {
                    ResolvedType::Internal(inner) => inner.ids,
                    ResolvedType::Package(_)
                    | ResolvedType::External {
                        is_stdlib: _,
                        origin: _,
                        member: _,
                    }
                    | ResolvedType::Union(_)
                    | ResolvedType::Builtin
                    | ResolvedType::InterfaceLiteral(_)
                    | ResolvedType::Unknown => return None,
                }
            }
        };
        let mut found: Option<(u32, String)> = None;
        for id in ids {
            let decl = self.index.types.get(id.idx())?;
            let name = signature_binding(Some(&decl.name), member);
            let Some(text) = self.stated(decl.file_id, &name) else {
                continue;
            };
            let stated = (decl.file_id.0, text);
            if found.as_ref().is_some_and(|known| *known != stated) {
                return None;
            }
            found = Some(stated);
        }
        found
    }

    fn call_signature(
        &mut self,
        start: u32,
        end: u32,
        callee: &str,
        part: &str,
    ) -> Option<CallSignature> {
        let mut sites = self
            .index
            .calls_at_start(self.file, start)
            .iter()
            .filter_map(|&(_, idx)| self.index.calls.get(idx))
            .filter(|site| {
                site.span.end_byte == end && site.callee == callee && !site.is_property_access
            });
        let site = sites.next()?;
        if sites.next().is_some() {
            return None;
        }
        let target = sole_certain_target(self.index, self.registry, site)?;
        let callable = self.index.callables.get(target.idx())?;
        let member = format!("{}(){part}", callable.name);
        let name = signature_binding(callable.owner_type.as_deref(), &member);
        Some(CallSignature {
            file: callable.file_id.0,
            text: self.stated(callable.file_id, &name)?,
            owner: callable.owner_type.clone(),
        })
    }
}

/// The type of the receiver of `call`, when the adapter of its file left one to the
/// workspace and it can be finished; `None` otherwise, and the receiver stays untyped.
pub(crate) fn receiver_type(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
) -> Option<ResolvedType> {
    let adapter = registry.by_id(index.files.get(call.file_id.idx())?.language_id)?;
    let name = receiver_type_binding(call.span);
    let binding = find_binding_in_scope(
        index,
        call.file_id,
        call.enclosing_callable,
        call.span,
        &name,
    )?;
    let BindingSource::ExplicitType { type_name } = &binding.source else {
        return None;
    };
    let depth = NESTING.get();
    if depth >= MAX_NESTING {
        return None;
    }
    NESTING.set(depth.saturating_add(1));
    let mut oracle = Oracle {
        index,
        registry,
        file: call.file_id,
    };
    let finished = adapter.finish_type(type_name, &call.callee, call.file_id.0, &mut oracle);
    NESTING.set(depth);
    let resolved = match finished? {
        FinishedType::Named { file, text } => {
            classify_type_expr(index, registry, FileId(file), &text)
        }
        FinishedType::Library(origin) => ResolvedType::External {
            is_stdlib: true,
            origin,
            member: None,
        },
    };
    (resolved != ResolvedType::Unknown).then_some(resolved)
}
