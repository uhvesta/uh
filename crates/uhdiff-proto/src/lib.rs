//! Protocol Buffers (`.proto`) schema support for `uhdiff`.

extern crate alloc;

pub mod extract;
pub mod generated;

use std::path::Path;

use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::ParseError;

/// [`Adapter`] implementation for `.proto` files.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct ProtoAdapter;

impl Adapter for ProtoAdapter {
    fn id(&self) -> &'static str {
        "proto"
    }

    /// Proto files declare no calls, so no external member is ever called through: the
    /// default `true` is never consulted.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// Proto files declare no calls: the default `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// Proto messages and services have no external bases with methods: unknown (`None`).
    fn external_base_member(&self, _base: &str, _method: &str) -> Option<bool> {
        None
    }

    /// No standard-library method sets are modelled: unknown (`false`), the default.
    fn lacks_stdlib_member(&self, _target: &str) -> bool {
        false
    }

    /// No standard-library signatures are modelled: unknown (`false`), the default.
    fn stdlib_result_is_input(&self, _target: &str) -> bool {
        false
    }

    /// Library subtyping is not modelled: unknown (`None`), the default.
    fn library_subtype(&self, _sub: &str, _base: &str) -> Option<bool> {
        None
    }

    /// Library member types by type argument are not modelled: `None`, the default.
    fn library_member_type(
        &self,
        _owner: &str,
        _receiver_type: &str,
        _step: &str,
        _arg_types: Option<&[Option<&str>]>,
    ) -> Option<String> {
        None
    }

    /// Library parameter types are not modelled: `None`, the default.
    fn library_param_type(&self, _call: LibraryCall<'_>, _arg_index: usize) -> Option<String> {
        None
    }

    /// The extractor writes no deferred type expressions: `None`, the default.
    fn finish_type(
        &self,
        _expr: &str,
        _callee: &str,
        _file: u32,
        _oracle: &mut dyn TypeOracle,
    ) -> Option<FinishedType> {
        None
    }

    /// The language has no declaration stubs: none, the default.
    fn declaration_stub_for(&self, _rel_path: &str) -> Vec<String> {
        Vec::new()
    }

    /// Type arguments are not inferred from a call's arguments: none, the default.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        _pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        vec![None; type_params.len()]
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

    /// Proto has no calls.
    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    /// Proto has no values.
    fn is_global_object(&self, _name: &str) -> bool {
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
    fn stdlib_type_alias(&self, _module: &str, _ty: &str) -> Option<(&'static str, &'static str)> {
        None
    }
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }
    fn provided_method_trait(&self, _method: &str) -> Option<&'static str> {
        None
    }
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
    }
    fn later_glob_imports_shadow(&self) -> bool {
        false
    }
    fn glob_import_exports(&self, name: &str) -> bool {
        !name.is_empty()
    }
    fn index_reads_declared_element(&self) -> bool {
        false
    }
    fn is_builtin_type(&self, _name: &str) -> bool {
        false
    }
    fn is_builtin_type_method(&self, method: &str) -> bool {
        self.is_builtin_method(method)
    }
    fn module_member_spec(&self, _spec: &str) -> Option<(String, String)> {
        None
    }
    fn external_type_identity(
        &self,
        _written: &str,
        _import: (&str, Option<&str>, Option<&str>),
    ) -> Option<(String, Option<String>)> {
        None
    }
    fn injected_definition_files(&self, _file_path: &str, _marker: &str) -> Vec<String> {
        Vec::new()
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

    fn external_member_return(
        &self,
        _is_stdlib: bool,
        _owner: &str,
        _member: &str,
        _slot: usize,
    ) -> Option<&'static str> {
        None
    }

    fn injected_binding_prefix(&self) -> Option<&'static str> {
        None
    }

    fn library_functional_arity(&self, _type_name: &str) -> Option<usize> {
        None
    }

    fn universal_object_method_origin(&self, _method: &str) -> Option<&'static str> {
        None
    }
}
