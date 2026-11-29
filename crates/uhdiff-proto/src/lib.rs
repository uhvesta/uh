//! Protocol Buffers (`.proto`) schema support for `uhdiff`.

extern crate alloc;

pub mod extract;
pub mod generated;

use std::path::Path;

use uhdiff_hir::hir;
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
use uhdiff_hir::parse::treesitter::ParseError;

/// [`Adapter`] implementation for `.proto` files.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct ProtoAdapter;

impl Adapter for ProtoAdapter {
    fn id(&self) -> &'static str {
        "proto"
    }

    fn matches_path(&self, path: &Path) -> bool {
        path.extension().and_then(|ext| ext.to_str()) == Some("proto")
    }

    fn is_test_path(&self, path: &Path) -> bool {
        path.file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_test.proto"))
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        Ok(extract::file(source))
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        import_path.starts_with("google/protobuf/")
    }

    fn is_builtin(&self, _name: &str) -> bool {
        false
    }

    fn library_lambda_param(&self, _target: LambdaTarget<'_>, _param_index: u32) -> Option<String> {
        None
    }

    fn is_builtin_method(&self, _name: &str) -> bool {
        false
    }

    fn is_stdlib_qualifier(&self, _qualifier: &str) -> bool {
        false
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    /// Proto has no build-constraint tags.
    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    /// The declared `package` is the module.
    fn file_module(&self, _rel_path: &str) -> Option<String> {
        None
    }

    fn resolve_import(&self, _importer_rel_path: &str, _spec: &str) -> Option<String> {
        None
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        self.resolve_import(importer_rel_path, spec)
            .into_iter()
            .collect()
    }

    /// Proto has no calls.
    fn implicit_self_bare_calls(&self) -> bool {
        false
    }

    /// Proto has no calls.
    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        false
    }

    /// Proto has no calls.
    fn bare_call_global_fallback(&self) -> bool {
        false
    }

    /// Services have no inheritance.
    fn self_calls_dispatch_to_overrides(&self) -> bool {
        false
    }
    fn subtyping(&self) -> Subtyping {
        Subtyping::Structural
    }

    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    /// Generated code adds accessors, but the HIR never sees calls on proto types.
    fn types_have_provided_methods(&self) -> bool {
        false
    }

    /// Outside its enclosing message a nested type must be spelled `Outer.Inner`; the
    /// extractor resolves in-scope short names itself.
    fn nested_types_match_simple_name(&self) -> bool {
        false
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        false
    }

    /// Members do not record the trait or interface they implement (the default).
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// No out-of-line module declarations: nothing links a `mod` item to a file (the default).
    fn mod_file_candidates(&self, _declarer_rel_path: &str, _name: &str) -> Vec<String> {
        Vec::new()
    }

    /// Two globs bringing in one name are ambiguous here; neither shadows the other.
    fn later_glob_imports_shadow(&self) -> bool {
        false
    }
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        false
    }
}
