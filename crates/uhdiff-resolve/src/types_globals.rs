//! Globals a workspace file defines on the runtime's global object (TS/JS `window.Store =
//! store`, a UMD wrapper's `root.Model = factory()`), recorded by the adapter as the
//! module-level binding `globalThis.<name>` ([`hir::GLOBAL_OBJECT_BINDING_PREFIX`]).
//!
//! Such a global is one value wherever the program runs: `window.<name>`, `globalThis.<name>`
//! (any name [`uhdiff_hir::language::Adapter::is_global_object`] gives the global object) and
//! a bare `<name>` that nothing in the file binds or imports all reach it. A child module of
//! the type layer kept in a sibling file.

use uhdiff_hir::hir::{self, BindingSource};
use uhdiff_hir::ids::{CallableId, FileId};
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::{IndexedBinding, Workspace, language_family};

use super::{
    ResolvedType, RootHints, find_binding_in_scope, resolve_root_segment, unique_global_where,
};

/// The binding by which one file of `file_id`'s language family defines the global `name`,
/// or `None` when no file does or several do.
fn defining_binding<'idx>(
    index: &'idx Workspace,
    file_id: FileId,
    name: &str,
) -> Option<&'idx IndexedBinding> {
    let family = language_family(index.files.get(file_id.idx())?.language_id);
    let marker = format!("{}{name}", hir::GLOBAL_OBJECT_BINDING_PREFIX);
    unique_global_where(index, &marker, |file| {
        language_family(file.language_id) == family
    })
}

/// Whether some file of the workspace defines the global `name` (in any language family).
pub(crate) fn defines_global(index: &Workspace, name: &str) -> bool {
    index
        .globals_named(&format!("{}{name}", hir::GLOBAL_OBJECT_BINDING_PREFIX))
        .is_some_and(|ids| !ids.is_empty())
}

/// The declaring file's path and module-level name of the value of the global `name`, as a
/// file of `file_id`'s language family sees it, when that value is a name of the file
/// (`self.track = track`, `window.track = function () {}`): a bare call `name()` runs the
/// function of that name there. `None` for a module's exports or no single defining file.
pub(crate) fn global_value_name(
    index: &Workspace,
    file_id: FileId,
    name: &str,
) -> Option<(String, String)> {
    if !defines_global(index, name) {
        return None;
    }
    let binding = defining_binding(index, file_id, name)?;
    let BindingSource::Alias { target } = &binding.source else {
        return None;
    };
    if target == hir::GLOBAL_OBJECT_MODULE {
        return None;
    }
    let declaring = index.files.get(binding.file_id.idx())?;
    Some((declaring.rel_path.clone(), target.clone()))
}

/// The type of the global `name` as a file of `file_id`'s language family sees it: the
/// declaring module itself ([`ResolvedType::Package`]) for a UMD factory's result, else the
/// type of the module-level value the declaring file assigned. `None` when no single file
/// defines the global or its value has no type.
pub(super) fn workspace_global(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    name: &str,
    depth: u8,
) -> Option<ResolvedType> {
    if !defines_global(index, name) {
        return None;
    }
    let binding = defining_binding(index, file_id, name)?;
    let BindingSource::Alias { target } = &binding.source else {
        return None;
    };
    // The declaring file names its own global's value by the module-level declaration.
    if binding.file_id == file_id && target == name {
        return None;
    }
    if target == hir::GLOBAL_OBJECT_MODULE {
        let declaring = index.files.get(binding.file_id.idx())?;
        return Some(ResolvedType::Package(declaring.rel_path.clone()));
    }
    let found = resolve_root_segment(
        index,
        registry,
        binding.file_id,
        (None, false),
        binding.span,
        target,
        depth.saturating_add(1),
        RootHints::default(),
    );
    (found != ResolvedType::Unknown).then_some(found)
}

/// `expr` without its leading global-object name when it reaches a workspace global through
/// it (`window.Model.build` is `Model.build`): the name is the runtime's global object (not a
/// local of that name), and the global after it is a workspace one the file does not shadow
/// with a local or import of its own name.
pub(super) fn through_global_object<'expr>(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    expr: &'expr str,
) -> Option<&'expr str> {
    let (object, rest) = expr.split_once('.')?;
    let file = index.files.get(file_id.idx())?;
    if !registry
        .by_id(file.language_id)
        .is_some_and(|adapter| adapter.is_global_object(object))
    {
        return None;
    }
    let name = rest.split(['.', '(', '[']).next()?;
    if name.is_empty()
        || !defines_global(index, name)
        || find_binding_in_scope(index, file_id, enclosing_callable, call_span, object).is_some()
        || find_binding_in_scope(index, file_id, enclosing_callable, call_span, name).is_some()
        || index.find_import(file_id, name).is_some()
        || defining_binding(index, file_id, name).is_none()
    {
        return None;
    }
    Some(rest)
}
