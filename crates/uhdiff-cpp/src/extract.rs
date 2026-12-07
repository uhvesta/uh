//! Lowers a parsed C/C++ CST into the language-agnostic [`hir::File`].

use alloc::collections::BTreeMap;
use core::{iter, mem};
use std::path::Path;

use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, Import, Param, TypeDecl,
    TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, TreeCursor, any_named_child, fields, for_each_named_child,
    for_each_named_child_cursor, kinds, parse_with, three_fields, two_fields,
};
use crate::fx::{FxHashMap, FxHashSet};
use crate::macros;
use crate::types::{clean_type, split_scope, split_top_level, strip_template_args};

/// Parses C/C++ source text and lowers it directly into a [`hir::File`].
///
/// Declaration-wrapping macros are neutralized first (byte offsets are preserved).
///
/// # Errors
///
/// Returns [`ParseError`] if the C++ Tree-sitter parser cannot be initialized or
/// fails to return a syntax tree.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    let (rewritten, definition_marks) = macros::neutralize(source);
    lower_source(&rewritten, definition_marks)
}

/// Lowers an already-parsed C/C++ [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    lower_source(source, Vec::new()).unwrap_or_default()
}

/// Parses and lowers `source`; `definition_marks` are the offsets of blanked definition macros.
fn lower_source(source: &str, definition_marks: Vec<usize>) -> Result<hir::File, ParseError> {
    let macro_src: String;
    let mut lowerer = parse_with(source, |parsed| {
        let root = AstNode::new(parsed.root_node());
        let mut namespaces = FxHashSet::default();
        let mut macro_namespaces = FxHashSet::default();
        let mut isolated_ns_types = FxHashSet::default();
        let mut extern_isolated_ns = FxHashSet::default();
        let mut has_inc = false;
        {
            let mut cursor = root.walk();
            let _has_detail = prescan_namespaces_cursor(
                &mut cursor,
                source,
                0,
                &mut namespaces,
                &mut macro_namespaces,
                &mut isolated_ns_types,
                &mut has_inc,
            );
            if !isolated_ns_types.is_empty() && has_inc {
                scan_using_isolated_ns_cursor(
                    &mut cursor,
                    source,
                    &isolated_ns_types,
                    &mut extern_isolated_ns,
                );
            }
        }
        let mut lowerer = Lowerer {
            src: source,
            hir: hir::File::default(),
            type_names: FxHashSet::default(),
            namespaces,
            macro_namespaces,
            ns_stack: Vec::new(),
            ns_counts: BTreeMap::new(),
            globals: FxHashSet::default(),
            first_ns: None,
            alias_scope: None,
            record_scope: None,
            is_header: is_header_source(root, source),
            is_guarded_tu: has_leading_ifndef_error_guard(root, source),
            in_anon_ns: false,
            static_members: FxHashSet::default(),
            virtual_members: FxHashMap::default(),
            prototypes: FxHashMap::default(),
            proto_default_calls: FxHashMap::default(),
            type_scopes: Vec::new(),
            local_aliases: Vec::new(),
            definition_marks,
            macro_bodies: Vec::new(),
            defined_macros: FxHashSet::default(),
            macro_counts: FxHashMap::default(),
            record_bases: FxHashMap::default(),
            nested_forward_decls: Vec::new(),
            isolated_ns_types,
            extern_isolated_ns,
            emitted_isolated_ns: FxHashSet::default(),
            using_decls: FxHashMap::default(),
            object_macro_aliases: FxHashMap::default(),
            specialization_bases: Vec::new(),
        };
        if !lowerer.is_guarded_tu {
            lowerer.items(root, None, &[]);
        }
        lowerer
    })?;
    if !lowerer.macro_bodies.is_empty() {
        let ranges: Vec<_> = lowerer.macro_bodies.iter().map(|body| body.0).collect();
        macro_src = macros::body_source(source, &ranges);
        let _parsed_bodies = parse_with(&macro_src, |parsed_bodies| {
            lowerer.src = &macro_src;
            lowerer.macro_calls(AstNode::new(parsed_bodies.root_node()));
        });
    }
    let package = lowerer
        .ns_counts
        .iter()
        .max_by_key(|&(_name, count)| *count)
        .map(|(name, _count)| name.clone())
        .or_else(|| lowerer.first_ns.clone());
    let mut hir = lowerer.hir;
    hir.package = package;
    hir.types = merge_alternatives(hir.types, &lowerer.type_scopes);
    link_template_specializations(&mut hir, &lowerer.specialization_bases);
    resolve_owner_type_aliases(&mut hir, &lowerer.namespaces);
    qualify_scoped_aliases(
        &mut hir,
        &lowerer.local_aliases,
        &lowerer.nested_forward_decls,
        &lowerer.macro_namespaces,
    );
    synthesize_begin_elem_fields(&mut hir);
    qualify_implicit_this_calls(&mut hir);
    inline_same_file_macro_calls(&mut hir, &lowerer.macro_counts);
    Ok(hir)
}

/// Alias substitutions of one scope: for type strings and for call expressions.
#[derive(Default)]
struct AliasSubs {
    /// Replacement of an alias name in type strings.
    types: BTreeMap<String, String>,
    /// Replacement of an alias name as a call-path root (`base::f()`): the aliased type's
    /// simple name (path roots are single segments), or its whole path when the target is
    /// a `std::` type or depends on a template parameter (`StreamBuf::traits_type`).
    paths: BTreeMap<String, String>,
    /// Replacement of an alias name as a constructor callee (`iterator(x)`): the path form for
    /// a class template or qualified target, else the type-string form (`uint64_t` has no
    /// constructor to link), spelled `Owner.alias` so it stays one callee.
    ctors: BTreeMap<String, String>,
}

impl AliasSubs {
    /// Records alias `name` with type-string form `type_form` aliasing `target`.
    fn insert(&mut self, name: &str, type_form: String, target: &str, tparams: &[String]) {
        let (scope, base) = split_scope(target);
        let head = strip_template_args(scope.first().unwrap_or(&base));
        let mut segments: Vec<String> = scope.iter().map(|seg| strip_template_args(seg)).collect();
        segments.push(strip_template_args(&base));
        let path_form = if head == "std" || tparams.contains(&head) {
            segments.join("::")
        } else {
            strip_template_args(&base)
        };
        let simple = !head.is_empty()
            && path_form
                .chars()
                .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == ':');
        if simple && path_form != name {
            if target.contains(['<', ':']) && !tparams.contains(&head) {
                drop(self.ctors.insert(name.to_owned(), path_form.clone()));
            } else {
                drop(
                    self.ctors
                        .insert(name.to_owned(), type_form.replace("::", ".")),
                );
            }
            drop(self.paths.insert(name.to_owned(), path_form));
        }
        drop(self.types.insert(name.to_owned(), type_form));
    }

    /// Records the record or enum `inner` nested in class `owner` (`SkipList.Node`): a bare
    /// `Node` in the owner's scope names `SkipList::Node` (or `SkipList::Node<T>` when `inner`
    /// inherits `owner`'s type parameters) as a type and `SkipList::Node` as a path root, and
    /// `Node(key)` constructs `SkipList.Node`.
    fn insert_nested(&mut self, inner: &str, owner: &str, inherited_tparams: &[String]) {
        let path = format!("{}::{inner}", owner.replace('.', "::"));
        drop(
            self.ctors
                .insert(inner.to_owned(), format!("{owner}.{inner}")),
        );
        drop(self.paths.insert(inner.to_owned(), path.clone()));
        let type_form = if inherited_tparams.is_empty() {
            path
        } else {
            format!("{path}<{}>", inherited_tparams.join(", "))
        };
        drop(self.types.insert(inner.to_owned(), type_form));
    }
}

/// Follows chained member aliases within `owner` (`reference -> value_type -> T`) and
/// container-base member aliases (`using original = std::vector<T, A>; using reference =
/// typename original::reference;` -> `T`).
fn resolve_member_alias_target(
    owner: &str,
    initial: &str,
    member_alias_targets: &FxHashMap<(&str, &str), &str>,
) -> String {
    let mut resolved = initial.to_owned();
    for _ in 0..4_u8 {
        if let Some(&next) = member_alias_targets.get(&(owner, resolved.as_str()))
            && next != resolved
        {
            resolved = next.to_owned();
        } else if let Some((base_alias, member_ty)) = resolved.split_once("::")
            && matches!(
                member_ty,
                "value_type" | "reference" | "const_reference" | "pointer" | "const_pointer"
            )
            && let Some(&container_ty) = member_alias_targets.get(&(owner, base_alias))
            && let Some(elem) = std_container_elem_type(container_ty)
        {
            resolved = elem;
        } else {
            break;
        }
    }
    resolved
}

/// Target shape of a same-file trait member alias (`Trait<T>::alias`).
enum TraitAliasTarget {
    /// Directly names type parameter `idx` (`typedef T single_t;`).
    Param(usize),
    /// Wraps type parameter `param_idx` as the first template argument of `wrapper`
    /// (`typedef unique_ptr<T, Deleter, Safe> single_t;`).
    Wrapped {
        /// Wrapper template name (`unique_ptr`, `shared_ptr`, ...).
        wrapper: String,
        /// Zero-based index of the wrapped type parameter on the trait.
        param_idx: usize,
    },
}

/// Builds a same-file map `(Trait, member_alias) -> TraitAliasTarget` for traits whose member
/// alias directly targets or wraps one of the trait's type parameters (e.g. `template <class T>
/// struct UniqueIf { typedef unique_ptr<T> single_t; };`).
fn build_trait_param_aliases(hir: &hir::File) -> FxHashMap<(String, String), TraitAliasTarget> {
    let tparams_by_type: FxHashMap<&str, &[String]> = hir
        .types
        .iter()
        .filter(|decl| decl.kind != TypeKind::Alias && !decl.type_params.is_empty())
        .map(|decl| (decl.name.as_str(), decl.type_params.as_slice()))
        .collect();
    hir.types
        .iter()
        .filter_map(|decl| {
            if decl.kind != TypeKind::Alias {
                return None;
            }
            let (owner, alias) = decl.name.rsplit_once('.')?;
            let target = decl.fields.first()?;
            let params = tparams_by_type.get(owner)?;
            if let Some(idx) = params.iter().position(|param| param == &target.type_name) {
                return Some((
                    (owner.to_owned(), alias.to_owned()),
                    TraitAliasTarget::Param(idx),
                ));
            }
            let open = target.type_name.find('<')?;
            let inner = target
                .type_name
                .get(open.saturating_add(1)..)
                .and_then(|rest| rest.strip_suffix('>'))?;
            let first_arg = split_top_level(inner).into_iter().next()?;
            let param_idx = params.iter().position(|param| param == &first_arg)?;
            let wrapper = target.type_name.get(..open)?.trim().to_owned();
            if wrapper.is_empty() {
                return None;
            }
            Some((
                (owner.to_owned(), alias.to_owned()),
                TraitAliasTarget::Wrapped { wrapper, param_idx },
            ))
        })
        .collect()
}

/// Simplifies a same-file dependent trait-alias type (`UniqueIf<T, true>::single_t` -> `T` or
/// `unique_ptr<T>`).
fn simplify_trait_alias(
    trait_param_aliases: &FxHashMap<(String, String), TraitAliasTarget>,
    ty: &mut String,
) {
    if trait_param_aliases.is_empty() || !ty.contains("::") {
        return;
    }
    let (scope, tail) = split_scope(ty);
    let Some(last_scope) = scope.last() else {
        return;
    };
    let Some(open) = last_scope.find('<') else {
        return;
    };
    let Some(inner) = last_scope
        .get(open.saturating_add(1)..)
        .and_then(|rest| rest.strip_suffix('>'))
    else {
        return;
    };
    let owner_base = last_scope.get(..open).unwrap_or_default().trim();
    let member_base = strip_template_args(&tail);
    if let Some(target) = trait_param_aliases.get(&(owner_base.to_owned(), member_base)) {
        match target {
            TraitAliasTarget::Param(param_idx) => {
                if let Some(arg) = split_top_level(inner).get(*param_idx) {
                    let cleaned = clean_type(arg);
                    if !cleaned.is_empty() {
                        *ty = cleaned;
                    }
                }
            }
            TraitAliasTarget::Wrapped { wrapper, param_idx } => {
                if let Some(arg) = split_top_level(inner).get(*param_idx) {
                    let cleaned = clean_type(arg);
                    if !cleaned.is_empty() {
                        *ty = format!("{wrapper}<{cleaned}>");
                    }
                }
            }
        }
    }
}

/// Builds a same-file map `(owner, alias_name) -> elem_type` for class member aliases that
/// target a standard container or smart-pointer template (`using original = std::vector<T>;`).
fn build_container_member_aliases(hir: &hir::File) -> FxHashMap<(String, String), String> {
    hir.types
        .iter()
        .filter_map(|decl| {
            if decl.kind != TypeKind::Alias {
                return None;
            }
            let (owner, alias) = decl.name.rsplit_once('.')?;
            let target = decl
                .alias_target
                .as_deref()
                .or_else(|| decl.fields.first().map(|field| field.type_name.as_str()))?;
            let elem = std_container_or_ptr_elem(target)?;
            Some(((owner.to_owned(), alias.to_owned()), elem))
        })
        .collect()
}

/// Extracts the element/pointee type from a container or smart-pointer template instantiation
/// (`std::vector<T>` -> `T`, `base_std::unique_ptr<T, D>` -> `T`).
fn std_container_or_ptr_elem(target: &str) -> Option<String> {
    if let Some(elem) = std_container_elem_type(target) {
        return Some(elem);
    }
    let (_scope, base) = split_scope(target);
    let base_name = strip_template_args(&base);
    if !matches!(
        base_name.as_str(),
        "unique_ptr" | "shared_ptr" | "weak_ptr" | "optional"
    ) {
        return None;
    }
    let open = base.find('<')?;
    let inner = base
        .get(open.saturating_add(1)..)
        .and_then(|rest| rest.strip_suffix('>'))?;
    split_top_level(inner)
        .into_iter()
        .next()
        .map(|arg| clean_type(&arg))
        .filter(|arg| !arg.is_empty() && !is_placeholder_type(arg))
}

/// Simplifies `Owner::alias::reference` / `::const_reference` / `::value_type` / `::pointer` /
/// `::const_pointer` to the element type of `Owner.alias` when `Owner.alias` aliases a container
/// or smart pointer.
fn simplify_container_member_typedef(
    aliases: &FxHashMap<(String, String), String>,
    ty: &mut String,
) {
    if aliases.is_empty() || !ty.contains("::") {
        return;
    }
    let (scope, tail) = split_scope(ty);
    if !matches!(
        tail.as_str(),
        "reference" | "const_reference" | "value_type" | "pointer" | "const_pointer"
    ) || scope.len() < 2
    {
        return;
    }
    let Some(alias_seg) = scope.last() else {
        return;
    };
    let owner_path = scope
        .get(..scope.len().saturating_sub(1))
        .unwrap_or_default()
        .iter()
        .map(|seg| strip_template_args(seg))
        .collect::<Vec<_>>()
        .join(".");
    if let Some(elem) = aliases.get(&(owner_path, strip_template_args(alias_seg))) {
        ty.clone_from(elem);
    }
}

/// Strips a leading namespace prefix (`ns::Type` -> `Type`) collected from top-level
/// `using ns::Sym;` declarations in this file.
fn strip_macro_namespace(macro_namespaces: &FxHashSet<String>, ty: &mut String) {
    if macro_namespaces.is_empty() || !ty.contains("::") {
        return;
    }
    let (scope, base) = split_scope(ty);
    if let Some(first) = scope.first()
        && macro_namespaces.contains(first.as_str())
    {
        let rest = scope.get(1..).unwrap_or_default();
        if rest.is_empty() {
            *ty = base;
        } else {
            *ty = format!("{}::{base}", rest.join("::"));
        }
    }
}

/// The member aliases and nested records of each class, and the local aliases of each callable.
fn alias_scopes(
    hir: &hir::File,
    local_aliases: &[(usize, String, String)],
    nested_forward_decls: &[(String, String)],
) -> (BTreeMap<String, AliasSubs>, BTreeMap<usize, AliasSubs>) {
    let mut member: BTreeMap<String, AliasSubs> = BTreeMap::new();
    let owner_tparams: FxHashMap<&str, &[String]> = hir
        .types
        .iter()
        .filter(|decl| decl.kind != TypeKind::Alias && !decl.type_params.is_empty())
        .map(|decl| (decl.name.as_str(), decl.type_params.as_slice()))
        .collect();
    for (owner, inner) in nested_forward_decls {
        if !is_specialization_owner(owner) {
            member
                .entry(owner.clone())
                .or_default()
                .insert_nested(inner, owner, &[]);
        }
    }
    for decl in &hir.types {
        if decl.kind != TypeKind::Alias
            && let Some((owner, inner)) = decl.name.rsplit_once('.')
            && !is_specialization_owner(owner)
        {
            let inherited = owner_tparams
                .get(owner)
                .copied()
                .filter(|params| decl.type_params == *params)
                .unwrap_or(&[]);
            member
                .entry(owner.to_owned())
                .or_default()
                .insert_nested(inner, owner, inherited);
        }
        if decl.kind != TypeKind::Alias
            && let Some((_prefix, simple)) = decl.name.rsplit_once('$')
            && !simple.is_empty()
            && !simple.contains(',')
        {
            // Function-local record (`Fn$State`): its bare name inside its own methods
            // refers to the scoped record itself.
            let entry = member.entry(decl.name.clone()).or_default();
            drop(entry.types.insert(simple.to_owned(), decl.name.clone()));
            drop(entry.paths.insert(simple.to_owned(), decl.name.clone()));
            drop(entry.ctors.insert(simple.to_owned(), decl.name.clone()));
        }
    }
    // Map `(owner, alias_name) -> direct target` so chained member aliases
    // (`using value_type = T; using reference = value_type&;`) transitively resolve to `T`.
    let member_alias_targets: FxHashMap<(&str, &str), &str> = hir
        .types
        .iter()
        .filter_map(|decl| {
            if decl.kind != TypeKind::Alias {
                return None;
            }
            let (owner, alias) = decl.name.rsplit_once('.')?;
            let target = decl.fields.first()?;
            Some(((owner, alias), target.type_name.as_str()))
        })
        .collect();
    for decl in &hir.types {
        if decl.kind == TypeKind::Alias
            && let Some((owner, alias)) = decl.name.rsplit_once('.')
            && let Some(target) = decl.fields.first()
        {
            let resolved_target =
                resolve_member_alias_target(owner, &target.type_name, &member_alias_targets);
            let aliases_owner_tparam = owner_tparams
                .get(owner)
                .is_some_and(|params| params.iter().any(|param| param == &resolved_target));
            let aliases_container = std_container_elem_type(&resolved_target).is_some();
            let type_form =
                if is_specialization_owner(owner) || aliases_owner_tparam || aliases_container {
                    resolved_target.clone()
                } else {
                    format!("{owner}::{alias}")
                };
            member.entry(owner.to_owned()).or_default().insert(
                alias,
                type_form,
                &resolved_target,
                &decl.type_params,
            );
        }
    }
    let mut local: BTreeMap<usize, AliasSubs> = BTreeMap::new();
    for (callable, name, target) in local_aliases {
        let tparams = hir
            .callables
            .get(*callable)
            .map_or_default(|decl| decl.type_params.clone());
        local
            .entry(*callable)
            .or_default()
            .insert(name, target.clone(), target, &tparams);
    }
    (member, local)
}

/// Rewrites references to scoped aliases into names the core can resolve.
///
/// A class's own member aliases (`using iterator = ...;` in `buffer`), referenced bare in its
/// fields, member aliases and method signatures and locals, become `buffer::iterator`, the
/// name of the alias declaration: the adapter turns off simple-name matching of nested names,
/// so a bare `type` or `iterator` elsewhere never binds to some class's member alias. Call
/// roots (`base::f()`, `iterator(x)`) take the aliased type itself, and so does every use of a
/// function-local alias (`using traits = float_traits<Float>;`).
///
/// Nested records and enums (`SkipList.Node`) are treated alike: a bare `Node` in `SkipList`,
/// or in a class nested in it, becomes `SkipList::Node`, while `Iterator` in another class
/// never binds to `SkipList`'s nested `Iterator`.
#[expect(
    clippy::too_many_lines,
    reason = "single pass rewriting type/callable/binding/call alias scopes in one file"
)]
fn qualify_scoped_aliases(
    hir: &mut hir::File,
    local_aliases: &[(usize, String, String)],
    nested_forward_decls: &[(String, String)],
    macro_namespaces: &FxHashSet<String>,
) {
    let (member, local) = alias_scopes(hir, local_aliases, nested_forward_decls);
    let container_member_aliases = build_container_member_aliases(hir);
    if member.is_empty()
        && local.is_empty()
        && container_member_aliases.is_empty()
        && macro_namespaces.is_empty()
    {
        return;
    }
    let owner_of = |callable: Option<usize>| -> Option<String> {
        hir.callables.get(callable?)?.owner_type.clone()
    };
    // A class's scope, then its enclosing classes' (`SkipList.Iterator`, then `SkipList`).
    let scopes_for = |owner: Option<&str>, callable: Option<usize>| -> Vec<&AliasSubs> {
        let enclosing = owner.into_iter().flat_map(|own| {
            iter::successors(Some(own), |scope| scope.rsplit_once('.').map(|pair| pair.0))
        });
        callable
            .and_then(|idx| local.get(&idx))
            .into_iter()
            .chain(enclosing.filter_map(|scope| member.get(scope)))
            .collect()
    };
    let call_owners: Vec<Option<String>> = hir
        .calls
        .iter()
        .map(|call| owner_of(call.enclosing_callable))
        .collect();
    let binding_owners: Vec<Option<String>> = hir
        .bindings
        .iter()
        .map(|binding| owner_of(binding.enclosing_callable))
        .collect();
    for decl in &mut hir.types {
        let owner = if decl.kind == TypeKind::Alias {
            decl.name
                .rsplit_once('.')
                .map(|(own, _alias)| own.to_owned())
        } else {
            Some(decl.name.clone())
        };
        let scopes = scopes_for(owner.as_deref(), None);
        let type_subs = scope_maps(&scopes, |subs| &subs.types);
        let path_subs = scope_maps(&scopes, |subs| &subs.paths);
        for field in &mut decl.fields {
            substitute_type_head(&type_subs, &path_subs, &mut field.type_name);
            simplify_container_member_typedef(&container_member_aliases, &mut field.type_name);
            strip_macro_namespace(macro_namespaces, &mut field.type_name);
        }
        if let Some(target) = &mut decl.alias_target {
            substitute_type_head(&type_subs, &path_subs, target);
            simplify_container_member_typedef(&container_member_aliases, target);
            strip_macro_namespace(macro_namespaces, target);
        }
    }
    let trait_param_aliases = build_trait_param_aliases(hir);
    for (idx, callable) in hir.callables.iter_mut().enumerate() {
        let scopes = scopes_for(callable.owner_type.as_deref(), Some(idx));
        let type_subs = scope_maps(&scopes, |subs| &subs.types);
        let path_subs = scope_maps(&scopes, |subs| &subs.paths);
        for param in &mut callable.params {
            substitute_type_head(&type_subs, &path_subs, &mut param.type_name);
            simplify_trait_alias(&trait_param_aliases, &mut param.type_name);
            simplify_container_member_typedef(&container_member_aliases, &mut param.type_name);
            strip_macro_namespace(macro_namespaces, &mut param.type_name);
        }
        for ret in &mut callable.return_types {
            substitute_type_head(&type_subs, &path_subs, ret);
            simplify_trait_alias(&trait_param_aliases, ret);
            simplify_container_member_typedef(&container_member_aliases, ret);
            strip_macro_namespace(macro_namespaces, ret);
        }
    }
    for (binding, owner) in hir.bindings.iter_mut().zip(binding_owners) {
        let scopes = scopes_for(owner.as_deref(), binding.enclosing_callable);
        if let BindingSource::ExplicitType { type_name } = &mut binding.source {
            substitute_type_head(
                &scope_maps(&scopes, |subs| &subs.types),
                &scope_maps(&scopes, |subs| &subs.paths),
                type_name,
            );
            simplify_container_member_typedef(&container_member_aliases, type_name);
            strip_macro_namespace(macro_namespaces, type_name);
        } else if let BindingSource::CallReturn {
            expr,
            return_index: _,
        } = &mut binding.source
        {
            let ctors = scope_maps(&scopes, |subs| &subs.ctors);
            if !ctors
                .iter()
                .any(|map| map.get(expr_head(expr)).is_some_and(|to| to.contains('.')))
            {
                substitute_head(&ctors, expr);
            }
        } else {
            // Other sources name no type.
        }
    }
    for (call, owner) in hir.calls.iter_mut().zip(call_owners) {
        let scopes = scopes_for(owner.as_deref(), call.enclosing_callable);
        substitute_call(
            &scope_maps(&scopes, |subs| &subs.paths),
            &scope_maps(&scopes, |subs| &subs.ctors),
            call,
        );
    }
}

/// Links class template specializations (`CountZeros$uint64_t`, `Atomic$T,...`) as anonymous
/// embedded bases on their primary template (`CountZeros`, `Atomic`) when the primary template
/// has no methods of its own (e.g. an empty trait struct or forward-declared primary template),
/// so calls through `Primary<Arg>::method()` or `Primary<Arg>.method()` resolve to them.
fn link_template_specializations(
    hir: &mut hir::File,
    specialization_bases: &[(String, String, Span)],
) {
    if specialization_bases.is_empty() {
        return;
    }
    let owners_with_methods: FxHashSet<&str> = hir
        .callables
        .iter()
        .filter_map(|callable| callable.owner_type.as_deref())
        .collect();
    let mut grouped: BTreeMap<&str, Vec<(&str, Span)>> = BTreeMap::new();
    for (primary, spec, span) in specialization_bases {
        if !owners_with_methods.contains(primary.as_str()) {
            grouped
                .entry(primary.as_str())
                .or_default()
                .push((spec.as_str(), *span));
        }
    }
    for (primary, specs) in grouped {
        if let Some(decl) = hir
            .types
            .iter_mut()
            .find(|decl| decl.kind != TypeKind::Alias && decl.name == primary)
        {
            // When the primary template is already defined (`struct CountZeros {};`), only link
            // a single specialization so multi-specialization traits don't cross-dispatch.
            if specs.len() != 1 {
                continue;
            }
            for (spec, span) in specs {
                if !decl
                    .fields
                    .iter()
                    .any(|field| field.name.is_none() && field.type_name == spec)
                {
                    decl.fields.push(Field::new(None, spec.to_owned(), span));
                }
            }
        } else {
            let mut fields = Vec::new();
            let first_span = specs
                .first()
                .map_or_else(|| Span::new(1, 1, 0, 0), |spec| spec.1);
            for (spec, span) in specs {
                if !fields
                    .iter()
                    .any(|field: &Field| field.name.is_none() && field.type_name == spec)
                {
                    fields.push(Field::new(None, spec.to_owned(), span));
                }
            }
            hir.types.push(TypeDecl::new(
                primary.to_owned(),
                TypeKind::Class,
                Vec::new(),
                fields,
                Vec::new(),
                None,
                first_span,
            ));
        }
    }
}

/// Rewrites out-of-line method owners that name a same-file top-level type alias
/// (`using Inner = Outer::Inner; void Inner::f() {}`) to the aliased nested type (`Outer.Inner`).
fn resolve_owner_type_aliases(hir: &mut hir::File, namespaces: &FxHashSet<String>) {
    let aliases: FxHashMap<String, String> = hir
        .types
        .iter()
        .filter(|decl| {
            decl.kind == TypeKind::Alias && !decl.name.contains('.') && decl.type_params.is_empty()
        })
        .filter_map(|decl| {
            let target = decl
                .alias_target
                .as_deref()
                .or_else(|| decl.fields.first().map(|field| field.type_name.as_str()))?;
            if !target.contains("::") || target.contains('<') {
                return None;
            }
            let (scope, base) = split_scope(target);
            let mut parts: Vec<String> = scope
                .into_iter()
                .skip_while(|seg| seg == "std" || namespaces.contains(seg.as_str()))
                .collect();
            if parts.is_empty() || base.is_empty() {
                return None;
            }
            parts.push(base);
            Some((decl.name.clone(), parts.join(".")))
        })
        .collect();
    if aliases.is_empty() {
        return;
    }
    for callable in &mut hir.callables {
        if let Some(owner) = callable.owner_type.as_mut()
            && let Some(resolved) = aliases.get(owner.as_str())
        {
            *owner = resolved.clone();
        }
    }
}

/// Synthesizes `#elem` fields on C++ iterable classes that implement the range-based `for`
/// protocol (`begin()` returning an iterator type with unary `operator*()`), when the class
/// does not already declare `operator[]` or inherit from a standard container.
fn synthesize_begin_elem_fields(hir: &mut hir::File) {
    let mut begin_returns: FxHashMap<String, (String, Span)> = FxHashMap::default();
    let mut deref_returns: FxHashMap<String, String> = FxHashMap::default();
    for callable in &hir.callables {
        let Some(owner) = callable.owner_type.as_deref() else {
            continue;
        };
        if callable.name == "begin"
            && callable.params.is_empty()
            && let Some(ret) = callable.return_types.first()
            && !ret.is_empty()
            && !is_placeholder_type(ret)
        {
            let _: &mut (String, Span) = begin_returns
                .entry(owner.to_owned())
                .or_insert_with(|| (ret.clone(), callable.span));
        } else if callable.name == "operator*"
            && callable.params.is_empty()
            && let Some(ret) = callable.return_types.first()
            && !ret.is_empty()
            && !is_placeholder_type(ret)
        {
            let _: &mut String = deref_returns
                .entry(owner.to_owned())
                .or_insert_with(|| ret.clone());
        } else {
            // Other methods do not participate in range-for element synthesis.
        }
    }
    if begin_returns.is_empty() {
        return;
    }
    let iter_tparams: FxHashMap<String, Vec<String>> = hir
        .types
        .iter()
        .filter(|decl| decl.kind != TypeKind::Alias)
        .map(|decl| (decl.name.clone(), decl.type_params.clone()))
        .collect();
    for decl in &mut hir.types {
        if decl.kind == TypeKind::Alias
            || decl
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some("#elem"))
        {
            continue;
        }
        let Some((iter_ret, span)) = begin_returns.get(&decl.name) else {
            continue;
        };
        let (scope, base) = split_scope(iter_ret);
        let base_name = strip_template_args(&base);
        let mut iter_parts: Vec<String> =
            scope.iter().map(|seg| strip_template_args(seg)).collect();
        iter_parts.push(base_name);
        let iter_key = iter_parts.join(".");
        let Some(deref_ty) = deref_returns.get(&iter_key) else {
            continue;
        };
        let resolved = if let Some(params) = iter_tparams.get(&iter_key)
            && let Some(idx) = params.iter().position(|param| param == deref_ty)
            && let Some(open) = base.find('<')
            && let Some(inner) = base
                .get(open.saturating_add(1)..)
                .and_then(|rest| rest.strip_suffix('>'))
            && let Some(arg) = split_top_level(inner).get(idx)
        {
            clean_type(arg)
        } else {
            deref_ty.clone()
        };
        push_elem_field(&resolved, &decl.name, *span, &mut decl.fields);
    }
}

/// Qualifies bare calls to same-file methods of the enclosing class (`ScopeAt(_).Bind()` ->
/// `this.ScopeAt(_).Bind()`, `auto x = Resolve(_);` -> `this.Resolve(_)`) so the core resolves
/// their return types on `this` instead of searching only free functions.
fn qualify_implicit_this_calls(hir: &mut hir::File) {
    let mut owner_methods: FxHashSet<(&str, &str)> = FxHashSet::default();
    let mut free_fns: FxHashSet<&str> = FxHashSet::default();
    for callable in &hir.callables {
        if let Some(owner) = callable.owner_type.as_deref() {
            let _: bool = owner_methods.insert((owner, callable.name.as_str()));
        } else {
            let _: bool = free_fns.insert(callable.name.as_str());
        }
    }
    if owner_methods.is_empty() {
        return;
    }
    let owner_of = |callable: Option<usize>| -> Option<&str> {
        hir.callables.get(callable?)?.owner_type.as_deref()
    };
    let should_prefix = |owner: &str, expr: &str| -> bool {
        let Some(open) = expr.find('(') else {
            return false;
        };
        let head = expr.get(..open).unwrap_or_default();
        let base = head.split('<').next().unwrap_or(head);
        !base.is_empty()
            && !base.contains(['.', ':', '[', ' '])
            && owner_methods.contains(&(owner, base))
            && !free_fns.contains(base)
    };
    for binding in &mut hir.bindings {
        let Some(owner) = owner_of(binding.enclosing_callable) else {
            continue;
        };
        if let BindingSource::CallReturn {
            expr,
            return_index: _,
        }
        | BindingSource::FieldAccess { expr } = &mut binding.source
            && should_prefix(owner, expr)
        {
            *expr = format!("this.{expr}");
        }
    }
    for call in &mut hir.calls {
        let Some(owner) = owner_of(call.enclosing_callable) else {
            continue;
        };
        if let Some(qual) = &mut call.qualifier
            && should_prefix(owner, qual)
        {
            *qual = format!("this.{qual}");
        }
    }
}

/// One map of each of `scopes`, innermost first.
fn scope_maps<'subs>(
    scopes: &[&'subs AliasSubs],
    pick: impl Fn(&'subs AliasSubs) -> &'subs BTreeMap<String, String>,
) -> Vec<&'subs BTreeMap<String, String>> {
    scopes.iter().map(|scope| pick(scope)).collect()
}

/// Applies [`substitute_head`] to a call's path qualifier (`paths`), or substitutes a bare
/// constructor callee (`ctors`).
fn substitute_call(
    paths: &[&BTreeMap<String, String>],
    ctors: &[&BTreeMap<String, String>],
    call: &mut CallSite,
) {
    if call.qualifier_is_path
        && let Some(qualifier) = call.qualifier.as_mut()
    {
        substitute_head(paths, qualifier);
    } else if call.qualifier.is_none()
        && let Some(target) = ctors.iter().find_map(|map| map.get(&call.callee))
    {
        // `iterator(x)`: a construction of the aliased type.
        let (scope, base) = split_scope(target);
        if !scope.is_empty() && !target.contains('.') {
            call.qualifier = Some(scope.join("::"));
            call.qualifier_is_path = true;
            call.callee = base;
        } else {
            call.callee.clone_from(target);
        }
    } else {
        // A receiver call (`it.next()`) or a call of a plain function.
    }
}

/// The leading identifier of `text` (`iterator` of `iterator::f(x)`).
fn expr_head(text: &str) -> &str {
    let end = text
        .find(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .unwrap_or(text.len());
    text.get(..end).unwrap_or_default()
}

/// Replaces the leading name of a type or path expression (`iterator`, `iterator::value_type`,
/// `iterator(...)`) by its substitute from the innermost scope of `subs` that names it.
fn substitute_head(subs: &[&BTreeMap<String, String>], text: &mut String) {
    if subs.is_empty() {
        return;
    }
    let head = expr_head(text);
    let rest = text.get(head.len()..).unwrap_or_default();
    if rest.starts_with('.') || rest.starts_with("->") {
        return;
    }
    if let Some(target) = subs.iter().find_map(|map| map.get(head)) {
        *text = format!("{target}{rest}");
    }
}

/// Replaces the leading name of a type expression (`Table::Iterator` -> `SkipList::Iterator`,
/// `base` -> `writer::base`) and recursively substitutes top-level template arguments
/// (`std::vector<HeapItem>` -> `std::vector<MergingIterator::HeapItem>`): when followed by
/// `::`, prefers the aliased target path (`paths`) so nested member types resolve through
/// template aliases.
fn substitute_type_head(
    types_subs: &[&BTreeMap<String, String>],
    paths_subs: &[&BTreeMap<String, String>],
    text: &mut String,
) {
    if types_subs.is_empty() && paths_subs.is_empty() {
        return;
    }
    let head = expr_head(text);
    let rest = text.get(head.len()..).unwrap_or_default();
    if rest.starts_with('.') || rest.starts_with("->") {
        return;
    }
    if matches!(
        rest,
        "::value_type" | "::reference" | "::const_reference" | "::pointer" | "::const_pointer"
    ) && let Some(target) = types_subs.iter().find_map(|map| map.get(head))
        && let Some(elem) = std_container_elem_type(target)
    {
        *text = elem;
        return;
    }
    if rest.starts_with("::")
        && let Some(target) = paths_subs.iter().find_map(|map| map.get(head))
    {
        *text = format!("{target}{rest}");
    } else if let Some(target) = types_subs.iter().find_map(|map| map.get(head)) {
        *text = format!("{target}{rest}");
    } else {
        // Head is not an alias in scope; still inspect template arguments below.
    }
    if let Some(open) = text.find('<') {
        let mut depth: i32 = 0;
        let mut close = None;
        for (offset, ch) in text.get(open..).unwrap_or_default().char_indices() {
            match ch {
                '<' => depth = depth.saturating_add(1),
                '>' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0_i32 {
                        close = Some(open.saturating_add(offset));
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(close_idx) = close {
            let prefix = text.get(..open).unwrap_or_default();
            let inner = text
                .get(open.saturating_add(1)..close_idx)
                .unwrap_or_default();
            let suffix = text.get(close_idx.saturating_add(1)..).unwrap_or_default();
            let raw_args = split_top_level(inner);
            let mut changed = false;
            let mut new_args = Vec::with_capacity(raw_args.len());
            for mut arg in raw_args {
                let before = arg.clone();
                substitute_type_head(types_subs, paths_subs, &mut arg);
                if arg != before {
                    changed = true;
                }
                new_args.push(arg);
            }
            if changed {
                *text = format!("{prefix}<{}>{suffix}", new_args.join(", "));
            }
        }
    }
}

/// Returns `true` if `decl` is an alias targeting `std::atomic<...>`.
fn is_std_atomic_alias(decl: &TypeDecl) -> bool {
    decl.kind == TypeKind::Alias
        && decl
            .alias_target
            .as_deref()
            .is_some_and(|target| target.starts_with("std::atomic"))
}

/// Merges same-kind declarations of one name in one namespace of a file: `#if`/`#else`
/// alternatives of a single entity (`typedef std::wstring filename_t;` vs `typedef std::string
/// filename_t;`). Two declarations would make the name ambiguous workspace-wide; the merged
/// one keeps the first span and the union of the fields. When an `#if`/`#else` alias pairs a
/// `std::atomic<...>` default with a non-atomic fallback (such as `null_atomic_int`), the
/// `std::atomic` target is kept exclusively so `.load()`/`.store()` never resolve to the
/// fallback stub.
fn merge_alternatives(types: Vec<TypeDecl>, scopes: &[String]) -> Vec<TypeDecl> {
    let mut out: Vec<TypeDecl> = Vec::with_capacity(types.len());
    let mut first_of: BTreeMap<(String, String, String), usize> = BTreeMap::new();
    for (idx, decl) in types.into_iter().enumerate() {
        let key_scope = scopes.get(idx).cloned().unwrap_or_default();
        let key = (
            key_scope.clone(),
            decl.name.clone(),
            format!("{:?}", decl.kind),
        );
        if let Some(kept) = first_of.get(&key).and_then(|&pos| out.get_mut(pos)) {
            if is_std_atomic_alias(&decl) && !is_std_atomic_alias(kept) {
                kept.fields = decl.fields;
                kept.alias_target = decl.alias_target;
                continue;
            }
            if is_std_atomic_alias(kept) && !is_std_atomic_alias(&decl) {
                continue;
            }
            for field in decl.fields {
                let duplicate = kept
                    .fields
                    .iter()
                    .any(|seen| seen.name == field.name && seen.type_name == field.type_name);
                if !duplicate {
                    kept.fields.push(field);
                }
            }
            continue;
        }
        let _: Option<usize> = first_of.insert(key, out.len());
        out.push(if key_scope.is_empty() {
            decl
        } else {
            decl.with_namespace(key_scope)
        });
    }
    out
}

/// Classifies a function definition by its owner: a constructor shares the owner's name.
fn callable_kind(owner: Option<&str>, name: &str) -> CallableKind {
    match owner {
        // A nested class's constructor (`SkipList.Node::Node`) is named by its last segment;
        // a specialization's constructor (`iterator_buffer$...::iterator_buffer`) shares the
        // base name before `$`.
        Some(own)
            if own
                .rsplit('.')
                .next()
                .map(|seg| seg.split('$').next().unwrap_or(seg))
                == Some(name) =>
        {
            CallableKind::Constructor
        }
        Some(_) => CallableKind::Method,
        None => CallableKind::Function,
    }
}

/// Common nested implementation namespace names that are often referenced from files that do
/// not themselves open a `namespace <name> { ... }` block.
const DETAIL_NAMESPACES: &[&str] = &["detail", "details"];

/// Returns `true` if `owner` is a disambiguated class template specialization name.
fn is_specialization_owner(owner: &str) -> bool {
    owner.contains('$')
}

/// Single-pass prescan over namespace/preprocessor containers that collects:
/// - every named namespace and namespace alias (`namespaces`),
/// - every nested sub-namespace declaring its own direct `detail` sub-namespace (`isolated`),
/// - whether any `#include` directive appears (`has_include`).
///
/// Returns `true` if `cursor`'s node directly contains a `namespace detail` declaration (including
/// through `#ifdef`/`#if`/`#else`/`#elif` blocks).
#[expect(
    clippy::too_many_lines,
    reason = "single-pass prescan over namespace, using, and preprocessor containers"
)]
fn prescan_namespaces_cursor(
    cursor: &mut TreeCursor<'_>,
    src: &str,
    depth: usize,
    namespaces: &mut FxHashSet<String>,
    macro_namespaces: &mut FxHashSet<String>,
    isolated: &mut FxHashSet<String>,
    has_include: &mut bool,
) -> bool {
    let ks = kinds();
    let fs = fields();
    let mut found_detail = false;
    for_each_named_child_cursor(cursor, |child_cursor| {
        let child = AstNode::new(child_cursor.node());
        let kind = child.kind_id();
        if kind == ks.preproc_include {
            *has_include = true;
        } else if (kind == ks.using_declaration || kind == ks.using_directive) && depth == 0 {
            let text = child.text(src);
            if let Some(rest) = text.trim_start().strip_prefix("using") {
                let target_spec = rest
                    .trim_start()
                    .strip_prefix("namespace")
                    .unwrap_or(rest)
                    .trim();
                let (scope, base) = split_scope(target_spec.trim_end_matches(';'));
                let first = scope.first().map_or(base.as_str(), String::as_str).trim();
                if !first.is_empty()
                    && first != "std"
                    && !scope.is_empty()
                    && macros::is_all_caps_macro(first)
                {
                    if !namespaces.contains(first) {
                        let _: bool = namespaces.insert(first.to_owned());
                    }
                    if !macro_namespaces.contains(first) {
                        let _: bool = macro_namespaces.insert(first.to_owned());
                    }
                }
            }
        } else if kind == ks.namespace_definition {
            let mut seg_count: usize = 0;
            let mut is_detail = false;
            let (name_node, body_node) = two_fields(child, fs.name, fs.body);
            if let Some(name) = name_node {
                for raw_seg in name.text(src).split("::") {
                    let seg = raw_seg.trim();
                    if !namespaces.contains(seg) {
                        let _: bool = namespaces.insert(seg.to_owned());
                    }
                    if !seg.is_empty() {
                        seg_count = seg_count.saturating_add(1);
                        if seg == "detail" {
                            is_detail = true;
                        }
                    }
                }
            }
            if is_detail {
                found_detail = true;
            }
            if let Some(body) = body_node {
                let mut body_cursor = body.walk();
                let child_has_detail = prescan_namespaces_cursor(
                    &mut body_cursor,
                    src,
                    depth.saturating_add(seg_count),
                    namespaces,
                    macro_namespaces,
                    isolated,
                    has_include,
                );
                if depth > 0
                    && child_has_detail
                    && let Some(name) = name_node
                {
                    for raw_seg in name.text(src).split("::") {
                        let seg = raw_seg.trim();
                        if !seg.is_empty()
                            && !DETAIL_NAMESPACES.contains(&seg)
                            && !isolated.contains(seg)
                        {
                            let _: bool = isolated.insert(seg.to_owned());
                        }
                    }
                }
            }
        } else if kind == ks.namespace_alias_definition {
            if let Some(name) = child.child_by_field_id(fs.name) {
                let text = name.text(src);
                if !namespaces.contains(text) {
                    let _: bool = namespaces.insert(text.to_owned());
                }
            }
        } else if kind == ks.preproc_ifdef
            || kind == ks.preproc_if
            || kind == ks.preproc_else
            || kind == ks.preproc_elif
        {
            if prescan_namespaces_cursor(
                child_cursor,
                src,
                depth,
                namespaces,
                macro_namespaces,
                isolated,
                has_include,
            ) {
                found_detail = true;
            }
        } else if kind == ks.declaration_list
            || kind == ks.linkage_specification
            || kind == ks.export_declaration
            || kind == ks.translation_unit
        {
            let _has_detail = prescan_namespaces_cursor(
                child_cursor,
                src,
                depth,
                namespaces,
                macro_namespaces,
                isolated,
                has_include,
            );
        } else {
            // Non-container declaration.
        }
    });
    found_detail
}

/// Scans `using <ns>::detail::...;` declarations to find externally declared isolated namespaces.
fn scan_using_isolated_ns_cursor(
    cursor: &mut TreeCursor<'_>,
    src: &str,
    isolated: &FxHashSet<String>,
    out: &mut FxHashSet<String>,
) {
    let ks = kinds();
    for_each_named_child_cursor(cursor, |child_cursor| {
        let kind = child_cursor.node().kind_id();
        if kind == ks.using_declaration {
            for_each_named_child_cursor(child_cursor, |inner_cursor| {
                let inner = AstNode::new(inner_cursor.node());
                if inner.kind_id() == ks.qualified_identifier {
                    let (scope, _base) = split_scope(inner.text(src));
                    if scope
                        .last()
                        .is_some_and(|last| DETAIL_NAMESPACES.contains(&last.as_str()))
                    {
                        for seg in &scope {
                            if isolated.contains(seg.as_str()) {
                                let _: bool = out.insert(seg.clone());
                            }
                        }
                    }
                }
            });
        } else if kind == ks.namespace_definition
            || kind == ks.declaration_list
            || kind == ks.preproc_ifdef
            || kind == ks.preproc_if
            || kind == ks.preproc_else
            || kind == ks.preproc_elif
            || kind == ks.linkage_specification
            || kind == ks.export_declaration
        {
            scan_using_isolated_ns_cursor(child_cursor, src, isolated, out);
        } else {
            // Other declaration.
        }
    });
}

/// Mutable lowering state for one file.
struct Lowerer<'src> {
    /// Source text (already macro-neutralized).
    src: &'src str,
    /// HIR under construction.
    hir: hir::File,
    /// Set of type names already pushed into `hir.types` for O(1) lookup.
    type_names: FxHashSet<String>,
    /// Every namespace name declared in this file.
    namespaces: FxHashSet<String>,
    /// Macro-defined namespace aliases (`ALL_CAPS_NAME`) discovered from top-level `using`
    /// declarations in this file, stripped from qualified type references (`LIB_NS::Foo` -> `Foo`).
    macro_namespaces: FxHashSet<String>,
    /// Currently open (named) namespaces, innermost last.
    ns_stack: Vec<String>,
    /// Number of free functions defined per innermost namespace.
    ns_counts: BTreeMap<String, usize>,
    /// Names of namespace-scope variables declared in this file.
    globals: FxHashSet<String>,
    /// Innermost name of the first named namespace (fallback package).
    first_ns: Option<String>,
    /// Enclosing class while lowering member type aliases.
    alias_scope: Option<String>,
    /// Name of the class whose body is being lowered (`SkipList`, `SkipList.Iterator`): the
    /// records and enums declared in it are named `Owner.Inner`.
    record_scope: Option<String>,
    /// Whether the file is a header (`#pragma once` / include guard): its `static` functions
    /// are copied into every includer, so they are not file-local.
    is_header: bool,
    /// Whether the file begins with a top-level `#ifndef MACRO` / `#error` guard, meaning it
    /// only compiles in an alternate build configuration (`-DMACRO`) and its free functions
    /// must not shadow or conflict with default-build definitions.
    is_guarded_tu: bool,
    /// Whether lowering is inside an anonymous namespace (internal linkage).
    in_anon_ns: bool,
    /// `(owner, method)` pairs declared `static` in a class body of this file.
    static_members: FxHashSet<(String, String)>,
    /// `(owner, method)` pairs declared `virtual` / `override` / `final` in a class body of
    /// this file, with whether they are `final`.
    virtual_members: FxHashMap<(String, String), bool>,
    /// Default-argument counts of prototypes seen so far, keyed by `(owner or "", name)`
    /// and then by parameter count: defaults live on the declaration, not the definition.
    prototypes: FxHashMap<(String, String), FxHashMap<usize, u32>>,
    /// Call sites inside default-argument expressions of prototypes in this file, keyed by
    /// `(owner or "", name, param_count)`, attached when the out-of-line definition is lowered.
    proto_default_calls: FxHashMap<(String, String, usize), Vec<CallSite>>,
    /// Namespace path of each entry of `hir.types` (parallel vector).
    type_scopes: Vec<String>,
    /// Function-local `using Name = Target;` aliases as `(callable, name, target)`.
    local_aliases: Vec<(usize, String, String)>,
    /// Byte offsets of blanked definition macros (`SAMPLE_INLINE`, `FMT_FUNC`).
    definition_marks: Vec<usize>,
    /// Function-like macros as `((define start, body start, body end), callable, params)`.
    macro_bodies: Vec<MacroBody>,
    /// Names of function-like `#define` macros lowered as callables in this file.
    defined_macros: FxHashSet<String>,
    /// Number of definitions seen for each function-like `#define` macro in this file.
    macro_counts: FxHashMap<String, usize>,
    /// Bare base-class names of each record defined so far (or being defined).
    record_bases: FxHashMap<String, FxHashSet<String>>,
    /// Forward-declared nested records (`class Table { struct Rep; };`) as `(owner, inner)`.
    nested_forward_decls: Vec<(String, String)>,
    /// Isolated sub-namespaces declared in this file (nested namespaces with their own `detail`).
    isolated_ns_types: FxHashSet<String>,
    /// Isolated sub-namespaces already declared in an included header (skip duplicate type decl).
    extern_isolated_ns: FxHashSet<String>,
    /// Isolated sub-namespaces for which a synthetic scope type has already been emitted.
    emitted_isolated_ns: FxHashSet<String>,
    /// Active `using ns::sym;` declarations in scope, mapping `sym` to its path qualifier.
    using_decls: FxHashMap<String, String>,
    /// Object-like `#define alias target` macros whose replacement is a plain identifier,
    /// mapping `alias` to its candidate target identifier(s) (multiple when defined across `#if` branches).
    object_macro_aliases: FxHashMap<String, Vec<String>>,
    /// Class template specializations `(primary_name, spec_name, span)` lowered in this file.
    specialization_bases: Vec<(String, String, Span)>,
}

/// A function-like macro whose replacement list is lowered as the callable's body.
type MacroBody = ((usize, usize, usize), usize, Vec<String>);

/// Arity shape of a parameter list.
#[derive(Default)]
struct Arity {
    /// Whether the last parameter is a C `...` or a parameter pack.
    is_variadic: bool,
    /// Number of parameters with default values.
    optional: u32,
}

/// Per-callable body-walking context.
struct BodyCtx<'own> {
    /// Index of the enclosing callable in [`hir::File::callables`].
    callable: usize,
    /// Owner type of the enclosing method, if any.
    owner: Option<&'own str>,
    /// Span of the whole callable (binding scope).
    scope: Span,
    /// Names of params and locals declared so far.
    locals: FxHashSet<String>,
    /// Local iterator/entry variables mapped to the underlying collection receiver expression
    /// (`for (auto& opt : m_options)` or `auto iter = m_options.find(...)`), so `opt.second`
    /// and `iter->second` index the collection's value type.
    map_iters: FxHashMap<String, String>,
    /// Explicit declared types of locals and parameters in scope (for `pair<A, B>` and
    /// `map<K, V>` element-type extraction).
    local_types: FxHashMap<String, String>,
    /// Local `pair<A, B>` / map-entry variables mapped to `(A, B)` so `.first` and `.second`
    /// resolve to their respective element types.
    pair_types: FxHashMap<String, (String, String)>,
    /// Template parameters in scope (calls to them are type conversions).
    tparams: &'own [String],
}

impl Lowerer<'_> {
    /// Pushes a type declaration, recording its namespace path.
    fn push_type(&mut self, decl: TypeDecl) {
        let _: bool = self.type_names.insert(decl.name.clone());
        self.type_scopes.push(self.ns_stack.join("::"));
        self.hir.types.push(decl);
    }

    /// The name of a record or enum declared as `raw` (`Iterator`, `SkipList<K, C>::Node`):
    /// `Owner.simple` inside the body of class `Owner`, or when an out-of-line definition
    /// qualifies it by enclosing classes ([`Self::enclosing_records`]); else `simple`. A
    /// specialization (`formatter<std.bitset<N>,Char>`) cannot be named through, so its
    /// members keep their simple names.
    fn nested_name(&self, raw: &str, simple: String) -> String {
        if let Some(owner) = self.record_scope.as_deref() {
            return if is_specialization_owner(owner) {
                simple
            } else {
                format!("{owner}.{simple}")
            };
        }
        let (scope, _last) = split_scope(raw);
        self.enclosing_records(&scope)
            .map_or_else(|| simple.clone(), |path| format!("{path}.{simple}"))
    }

    /// The dotted path (`SkipList`, `MemTable`) of the trailing scope segments of an
    /// out-of-line definition (`SkipList<Key, Comparator>::Iterator::Next`,
    /// `MemTable::KeyComparator::operator()`) that this file does not open as namespaces:
    /// the enclosing classes, named as their nested members are. A namespace the file never
    /// opens (e.g. `sinks/sink-inl.h` `sinks::sink::should_log`) stays in the path
    /// (`sinks.sink`); the core binds such a qualifier through the type's namespace. `None`
    /// when no segment qualifies.
    fn enclosing_records(&self, scope: &[String]) -> Option<String> {
        let mut path: Vec<String> = Vec::new();
        for seg in scope.iter().rev() {
            let bare = strip_template_args(seg);
            if bare.is_empty() || self.namespaces.contains(&bare) {
                break;
            }
            path.push(bare);
        }
        if path.is_empty() {
            return None;
        }
        path.reverse();
        // An enclosing class that is itself nested (`Outer::Mid::Inner`): use the name it was
        // declared under.
        let joined = path.join(".");
        let full = self
            .hir
            .types
            .iter()
            .map(|decl| decl.name.as_str())
            .find(|name| *name == joined || name.ends_with(&format!(".{joined}")))
            .map_or_else(|| joined.clone(), str::to_owned);
        Some(full)
    }

    /// Returns the source text of `node`.
    fn text(&self, node: AstNode<'_>) -> &str {
        node.text(self.src)
    }

    /// Walks a translation unit, namespace body, or linkage/preprocessor block.
    fn items(&mut self, container: AstNode<'_>, owner: Option<&str>, tparams: &[String]) {
        for_each_named_child(container, |child| self.item(child, owner, tparams));
    }

    /// Lowers one namespace-scope declaration.
    fn item(&mut self, child: AstNode<'_>, owner: Option<&str>, tparams: &[String]) {
        let ks = kinds();
        let kind = child.kind_id();
        if kind == ks.preproc_include {
            self.include(child);
        } else if kind == ks.namespace_definition {
            self.namespace(child);
        } else if kind == ks.namespace_alias_definition {
            self.namespace_alias(child);
        } else if kind == ks.class_specifier {
            self.record(child, TypeKind::Class, tparams);
        } else if kind == ks.struct_specifier || kind == ks.union_specifier {
            self.record(child, TypeKind::Struct, tparams);
        } else if kind == ks.enum_specifier {
            self.enumeration(child);
        } else if kind == ks.alias_declaration {
            self.alias(child, tparams);
        } else if kind == ks.using_declaration || kind == ks.using_directive {
            self.using_declaration(child, true);
        } else if kind == ks.type_definition {
            self.typedef(child, tparams);
        } else if kind == ks.function_definition {
            self.function(child, owner, tparams);
        } else if kind == ks.template_declaration {
            let params = template_params(child, self.src);
            for_each_named_child(child, |inner| {
                if inner.kind_id() != ks.template_parameter_list {
                    self.item(inner, owner, &params);
                }
            });
        } else if kind == ks.declaration {
            self.declaration(child, owner, tparams);
        } else if kind == ks.preproc_function_def {
            self.function_macro(child);
        } else if kind == ks.preproc_def {
            self.object_macro(child);
        } else if kind == ks.preproc_ifdef
            || kind == ks.preproc_if
            || kind == ks.preproc_else
            || kind == ks.preproc_elif
            || kind == ks.linkage_specification
            || kind == ks.declaration_list
            || kind == ks.export_declaration
        {
            self.items(child, owner, tparams);
        } else {
            // Other top-level node.
        }
    }

    /// Lowers `#include "foo.h"` / `#include <vector>`.
    fn include(&mut self, node: AstNode<'_>) {
        let Some(path_node) = node.child_by_field_id(fields().path) else {
            return;
        };
        let raw = self.text(path_node);
        let is_quoted = raw.starts_with('"');
        let path = raw
            .trim_matches(|ch| matches!(ch, '"' | '<' | '>'))
            .to_owned();
        let has_hdr_ext = Path::new(&path).extension().is_some_and(|ext| {
            ext.eq_ignore_ascii_case("h")
                || ext.eq_ignore_ascii_case("hpp")
                || ext.eq_ignore_ascii_case("hh")
                || ext.eq_ignore_ascii_case("hxx")
        });
        let span = node.span();
        self.hir
            .imports
            .push(Import::new(path.clone(), None, None, false, span));
        if is_quoted && has_hdr_ext {
            self.hir
                .imports
                .push(Import::new(format!("{path}#impl"), None, None, false, span));
        }
    }

    /// Lowers a (possibly nested `a::b`) named or anonymous namespace.
    fn namespace(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (name_node, body_node) = two_fields(node, fs.name, fs.body);
        let name = name_node.map(|n| self.text(n).to_owned());
        let segments: Vec<String> = name
            .iter()
            .flat_map(|raw| raw.split("::"))
            .map(|seg| seg.trim().to_owned())
            .filter(|seg| !seg.is_empty())
            .collect();
        let depth = self.ns_stack.len();
        if self.first_ns.is_none() {
            self.first_ns = segments.last().cloned();
        }
        let outer_anon = self.in_anon_ns;
        let outer_usings = self.using_decls.clone();
        self.in_anon_ns |= segments.is_empty();
        if let Some(body) = body_node {
            for seg in &segments {
                if depth > 0
                    && self.isolated_ns_types.contains(seg.as_str())
                    && !self.extern_isolated_ns.contains(seg.as_str())
                    && self.emitted_isolated_ns.insert(seg.clone())
                {
                    self.push_type(TypeDecl::new(
                        seg.clone(),
                        TypeKind::Struct,
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        None,
                        node.span(),
                    ));
                }
            }
            self.ns_stack.extend(segments);
            self.items(body, None, &[]);
        } else {
            self.ns_stack.extend(segments);
        }
        self.ns_stack.truncate(depth);
        self.in_anon_ns = outer_anon;
        self.using_decls = outer_usings;
    }

    /// Records a `using namespace ns;` directive or `using ns::sym;` declaration as an
    /// [`Import`], while preserving isolated-namespace qualification for `using ns::detail::sym;`.
    fn using_declaration(&mut self, node: AstNode<'_>, record_isolated: bool) {
        let ks = kinds();
        let qual_kind = ks.qualified_identifier;
        let ident_kind = ks.identifier;
        let is_directive = node.kind_id() == ks.using_directive
            || node.named_child(0).is_some_and(|child| {
                let prefix = self
                    .src
                    .get(node.start_byte()..child.start_byte())
                    .unwrap_or("");
                prefix
                    .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
                    .any(|tok| tok == "namespace")
            });
        if is_directive {
            let target_text = node
                .named_child(0)
                .filter(|child| {
                    let ck = child.kind_id();
                    ck == qual_kind || ck == ident_kind
                })
                .map(|child| self.text(child))
                .or_else(|| {
                    self.text(node)
                        .trim_start()
                        .strip_prefix("using")
                        .and_then(|rest| rest.trim_start().strip_prefix("namespace"))
                        .map(|rest| rest.trim().trim_end_matches(';'))
                });
            if let Some(raw) = target_text {
                let (scope, base) = split_scope(raw);
                let mut parts: Vec<String> = scope
                    .iter()
                    .map(|seg| strip_template_args(seg))
                    .filter(|seg| !seg.is_empty())
                    .collect();
                let tail = strip_template_args(&base);
                if !tail.is_empty() {
                    parts.push(tail);
                }
                if !parts.is_empty() {
                    self.hir.imports.push(Import::new(
                        parts.join("::"),
                        None,
                        None,
                        true,
                        node.span(),
                    ));
                }
            }
            return;
        }
        for_each_named_child(node, |child| {
            if child.kind_id() != qual_kind {
                return;
            }
            let (scope, base) = split_scope(self.text(child));
            let name = strip_template_args(&base);
            if name.is_empty() || scope.is_empty() {
                return;
            }
            let scope_segments: Vec<String> = scope
                .iter()
                .map(|seg| strip_template_args(seg))
                .filter(|seg| !seg.is_empty())
                .collect();
            if scope_segments.is_empty() {
                return;
            }
            self.hir.imports.push(Import::new(
                scope_segments.join("::"),
                Some(name.clone()),
                None,
                false,
                node.span(),
            ));
            if record_isolated
                && let Some(qual) = scope_segments
                    .iter()
                    .rev()
                    .find(|seg| self.isolated_ns_types.contains(seg.as_str()))
                    .cloned()
            {
                drop(self.using_decls.insert(name, qual));
            }
        });
    }

    /// Returns the enclosing isolated sub-namespace name (a nested namespace that declares
    /// its own `detail` sub-namespace), if any.
    fn isolated_ns(&self) -> Option<&str> {
        self.ns_stack
            .iter()
            .find(|seg| self.isolated_ns_types.contains(seg.as_str()))
            .map(String::as_str)
    }

    /// Lowers `namespace fs = std::filesystem;` into an aliased import.
    fn namespace_alias(&mut self, node: AstNode<'_>) {
        let Some(name) = node.child_by_field_id(fields().name) else {
            return;
        };
        let alias = self.text(name).to_owned();
        let target = self
            .text(node)
            .split_once('=')
            .map(|(_lhs, rhs)| rhs.trim().trim_end_matches(';').trim().to_owned());
        if let Some(path) = target.filter(|path| !path.is_empty()) {
            if let Some(existing) = self
                .hir
                .imports
                .iter_mut()
                .find(|imp| imp.alias.as_deref() == Some(alias.as_str()))
            {
                if existing.path == "std" && path != "std" {
                    existing.path = path;
                    existing.span = node.span();
                }
                return;
            }
            self.hir
                .imports
                .push(Import::new(path, None, Some(alias), false, node.span()));
        }
    }

    /// Lowers a namespace-scope `declaration` (variables, nested specifiers).
    fn declaration(&mut self, node: AstNode<'_>, owner: Option<&str>, tparams: &[String]) {
        let Some(type_node) = node.child_by_field_id(fields().type_) else {
            return;
        };
        let type_name = self.specifier_type(type_node, tparams);
        let ks = kinds();
        for_each_named_child(node, |decl| {
            if contains_function_declarator(decl) {
                self.prototype(decl, owner.unwrap_or(""));
                return;
            }
            let dk = decl.kind_id();
            if dk != ks.identifier
                && dk != ks.init_declarator
                && dk != ks.pointer_declarator
                && dk != ks.reference_declarator
                && dk != ks.array_declarator
            {
                return;
            }
            let Some(name) = declarator_name(decl, self.src) else {
                return;
            };
            let _: bool = self.globals.insert(name.clone());
            if let Some(ty) = type_name.as_deref().filter(|ty| !is_placeholder_type(ty)) {
                let bound_ty = if dk == ks.array_declarator || is_double_pointer(decl) {
                    format!("{ty}[]")
                } else {
                    ty.to_owned()
                };
                self.hir.bindings.push(Binding::new(
                    name,
                    BindingSource::ExplicitType {
                        type_name: bound_ty,
                    },
                    None,
                    Span::new(1, u32::MAX, 0, u32::MAX),
                    decl.span(),
                ));
            }
        });
    }

    /// Returns the cleaned type of a type specifier, lowering inline records/enums.
    fn specifier_type(&mut self, type_node: AstNode<'_>, tparams: &[String]) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let tk = type_node.kind_id();
        if tk == ks.class_specifier
            || tk == ks.struct_specifier
            || tk == ks.union_specifier
            || tk == ks.enum_specifier
        {
            let (name_node, body_node) = two_fields(type_node, fs.name, fs.body);
            if body_node.is_some() {
                if tk == ks.class_specifier {
                    self.record(type_node, TypeKind::Class, tparams);
                } else if tk == ks.enum_specifier {
                    self.enumeration(type_node);
                } else {
                    self.record(type_node, TypeKind::Struct, tparams);
                }
            }
            name_node.map(|name| record_name(self.text(name), tparams))
        } else {
            Some(clean_type(self.text(type_node)))
        }
    }

    /// Lowers a class/struct/union definition (forward declarations are skipped).
    fn record(&mut self, node: AstNode<'_>, kind: TypeKind, tparams: &[String]) {
        let fs = fields();
        let (Some(name_node), Some(body)) = two_fields(node, fs.name, fs.body) else {
            return;
        };
        let raw_name = self.text(name_node).to_owned();
        let simple = record_name(&raw_name, tparams);
        if simple.is_empty() {
            return;
        }
        let name = self.nested_name(&raw_name, simple);
        if raw_name.contains('<')
            && self.ns_stack.first().map(String::as_str) != Some("std")
            && let Some((primary, _args)) = name.split_once('$')
            && !primary.is_empty()
        {
            self.specialization_bases
                .push((primary.to_owned(), name.clone(), node.span()));
        }
        let ks = kinds();
        let mut fields = Vec::new();
        for_each_named_child(node, |clause| {
            if clause.kind_id() != ks.base_class_clause {
                return;
            }
            for_each_named_child(clause, |base| {
                let bk = base.kind_id();
                if bk == ks.type_identifier
                    || bk == ks.qualified_identifier
                    || bk == ks.template_type
                {
                    let base_ty = clean_type(self.text(base));
                    let (_scope, bare) = split_scope(&base_ty);
                    let _: bool = self
                        .record_bases
                        .entry(name.clone())
                        .or_default()
                        .insert(strip_template_args(&bare));
                    let refs = type_arg_refs(base, self.src, tparams, &base_ty);
                    let base_span = base.span();
                    if let Some(elem_ty) = std_container_elem_type(&base_ty) {
                        push_elem_field(&elem_ty, &name, base_span, &mut fields);
                    }
                    if !tparams.contains(&base_ty) {
                        fields.push(Field::new(None, base_ty, base_span));
                    }
                    push_refs("", refs, base_span, &mut fields);
                }
            });
        });
        let outer = self.record_scope.replace(name.clone());
        self.members(body, &name, tparams, &mut fields);
        self.record_scope = outer;
        self.push_type(TypeDecl::new(
            name,
            kind,
            tparams.to_vec(),
            fields,
            Vec::new(),
            None,
            node.span(),
        ));
    }

    /// Walks a class body: fields, inline methods, nested types, member templates.
    fn members(
        &mut self,
        body: AstNode<'_>,
        owner: &str,
        tparams: &[String],
        fields: &mut Vec<Field>,
    ) {
        let ks = kinds();
        for_each_named_child(body, |member| {
            let mk = member.kind_id();
            if mk == ks.field_declaration {
                self.field(member, owner, tparams, fields);
            } else if mk == ks.declaration {
                self.declaration(member, Some(owner), tparams);
            } else if mk == ks.function_definition {
                self.function(member, Some(owner), tparams);
                self.record_deref_target(member, owner, fields);
                self.record_elem_target(member, owner, fields);
            } else if mk == ks.template_declaration {
                let mut params = tparams.to_vec();
                params.extend(template_params(member, self.src));
                for_each_named_child(member, |inner| {
                    let ik = inner.kind_id();
                    if ik == ks.function_definition {
                        self.function(inner, Some(owner), &params);
                        self.record_deref_target(inner, owner, fields);
                        self.record_elem_target(inner, owner, fields);
                    } else if ik == ks.class_specifier {
                        self.record(inner, TypeKind::Class, &params);
                    } else if ik == ks.struct_specifier {
                        self.record(inner, TypeKind::Struct, &params);
                    } else if ik == ks.alias_declaration {
                        self.alias(inner, &params);
                    } else {
                        // Other member template.
                    }
                });
            } else if mk == ks.friend_declaration {
                for_each_named_child(member, |inner| {
                    if inner.kind_id() == ks.function_definition {
                        self.function(inner, None, tparams);
                    }
                });
            } else if mk == ks.alias_declaration || mk == ks.type_definition {
                let outer = self.alias_scope.replace(owner.to_owned());
                if mk == ks.alias_declaration {
                    self.alias(member, tparams);
                } else {
                    self.typedef(member, tparams);
                }
                self.alias_scope = outer;
            } else if mk == ks.preproc_ifdef
                || mk == ks.preproc_if
                || mk == ks.preproc_else
                || mk == ks.preproc_elif
            {
                self.members(member, owner, tparams, fields);
            } else {
                // Other class body item.
            }
        });
    }

    /// Lowers a `field_declaration` into fields (method prototypes are skipped).
    fn field(
        &mut self,
        node: AstNode<'_>,
        owner: &str,
        tparams: &[String],
        out_fields: &mut Vec<Field>,
    ) {
        let fs = fields();
        let Some(type_node) = node.child_by_field_id(fs.type_) else {
            return;
        };
        let ks = kinds();
        let Some(type_name) = self.specifier_type(type_node, tparams) else {
            self.anonymous_inline_record_field(node, type_node, owner, tparams, out_fields);
            return;
        };
        let mut saw_declarator = false;
        for_each_named_child(node, |decl| {
            if contains_function_declarator(decl) {
                saw_declarator = true;
                if has_storage_class(node, self.src, "static")
                    && let Some(name) = declarator_name(decl, self.src)
                {
                    let _: bool = self.static_members.insert((owner.to_owned(), name));
                }
                if let Some(is_final) = virtual_marker(node, decl, self.src)
                    && let Some(name) = declarator_name(decl, self.src)
                {
                    let _: Option<bool> = self
                        .virtual_members
                        .insert((owner.to_owned(), name), is_final);
                }
                self.prototype(decl, owner);
                self.pure_virtual(node, decl, owner, tparams);
                if self.is_arrow_operator_decl(decl) {
                    push_deref_field(&type_name, owner, decl.span(), out_fields);
                }
                if self.is_subscript_operator_decl(decl) {
                    push_elem_field(&type_name, owner, decl.span(), out_fields);
                }
                return;
            }
            let dk = decl.kind_id();
            if dk != ks.field_identifier
                && dk != ks.pointer_declarator
                && dk != ks.reference_declarator
                && dk != ks.array_declarator
                && dk != ks.init_declarator
                && dk != ks.attributed_declarator
            {
                return;
            }
            saw_declarator = true;
            let Some(name) = declarator_name(decl, self.src) else {
                return;
            };
            let field_ty = if dk == ks.array_declarator || is_double_pointer(decl) {
                format!("{type_name}[]")
            } else {
                type_name.clone()
            };
            let refs = type_arg_refs(type_node, self.src, tparams, &type_name);
            let decl_span = decl.span();
            out_fields.push(Field::new(Some(name.clone()), field_ty, decl_span));
            push_refs(&name, refs, decl_span, out_fields);
        });
        let tk = type_node.kind_id();
        if !saw_declarator
            && (tk == ks.class_specifier || tk == ks.struct_specifier || tk == ks.union_specifier)
        {
            let (nested_name, nested_body) = two_fields(type_node, fs.name, fs.body);
            if nested_body.is_none()
                && let Some(nested) = nested_name
            {
                let simple = record_name(self.text(nested), tparams);
                if !simple.is_empty() {
                    self.nested_forward_decls.push((owner.to_owned(), simple));
                }
            }
        }
    }

    /// Lowers an anonymous inline `struct { ... } field_name;` or anonymous `union { ... };`.
    fn anonymous_inline_record_field(
        &mut self,
        node: AstNode<'_>,
        type_node: AstNode<'_>,
        owner: &str,
        tparams: &[String],
        out_fields: &mut Vec<Field>,
    ) {
        let ks = kinds();
        let fs = fields();
        let tk = type_node.kind_id();
        if tk != ks.struct_specifier && tk != ks.class_specifier && tk != ks.union_specifier {
            return;
        }
        let Some(body) = type_node.child_by_field_id(fs.body) else {
            return;
        };
        let mut decls = Vec::new();
        for_each_named_child(node, |decl| {
            let dk = decl.kind_id();
            if (dk == ks.field_identifier
                || dk == ks.pointer_declarator
                || dk == ks.reference_declarator
                || dk == ks.array_declarator
                || dk == ks.init_declarator
                || dk == ks.attributed_declarator)
                && let Some(name) = declarator_name(decl, self.src)
            {
                decls.push((name, dk == ks.array_declarator, decl.span()));
            }
        });
        let Some((first_name, _, _)) = decls.first() else {
            // Anonymous union/struct without declarator: promote members into `owner`.
            self.members(body, owner, tparams, out_fields);
            return;
        };
        let synth_name = format!("{owner}.{first_name}$anon");
        let mut anon_fields = Vec::new();
        let outer = self.record_scope.replace(synth_name.clone());
        self.members(body, &synth_name, tparams, &mut anon_fields);
        self.record_scope = outer;
        let kind = if tk == ks.class_specifier {
            TypeKind::Class
        } else {
            TypeKind::Struct
        };
        self.push_type(TypeDecl::new(
            synth_name.clone(),
            kind,
            tparams.to_vec(),
            anon_fields,
            Vec::new(),
            None,
            type_node.span(),
        ));
        let field_base_ty = synth_name.replace('.', "::");
        for (name, is_array, decl_span) in decls {
            let field_ty = if is_array {
                format!("{field_base_ty}[]")
            } else {
                field_base_ty.clone()
            };
            out_fields.push(Field::new(Some(name), field_ty, decl_span));
        }
    }

    /// Records an `operator->` method's return type as an anonymous embedded base on `owner`,
    /// so member calls through smart-pointer or handle wrappers (`ptr->method()`) resolve on
    /// the target type (including generic substitution for template wrappers like `Wrap<T>`).
    fn record_deref_target(&self, node: AstNode<'_>, owner: &str, out_fields: &mut Vec<Field>) {
        let fs = fields();
        let (Some(type_node), Some(decl)) = two_fields(node, fs.type_, fs.declarator) else {
            return;
        };
        if !self.is_arrow_operator_decl(decl) {
            return;
        }
        let target = clean_type(self.text(type_node));
        push_deref_field(&target, owner, node.span(), out_fields);
    }

    /// Returns `true` if `decl` declares `operator->` or unary `operator*()`.
    fn is_arrow_operator_decl(&self, decl: AstNode<'_>) -> bool {
        let Some(func_decl) = find_function_declarator(decl) else {
            return false;
        };
        let Some(name_node) = self.declared_name(func_decl) else {
            return false;
        };
        let raw = self.text(name_node).trim();
        let Some(op) = raw.strip_prefix("operator").map(str::trim) else {
            return false;
        };
        op == "->"
            || (op == "*"
                && parameter_list(func_decl).is_some_and(|list| self.params(list).0.is_empty()))
    }

    /// Records an `operator[]` method's return type as the `#elem` field on `owner`, so
    /// subscript expressions (`container[i]`) and range-for loops (`for (auto &x : container)`)
    /// resolve on the element type (including generic substitution).
    fn record_elem_target(&self, node: AstNode<'_>, owner: &str, out_fields: &mut Vec<Field>) {
        let fs = fields();
        let (Some(type_node), Some(decl)) = two_fields(node, fs.type_, fs.declarator) else {
            return;
        };
        if !self.is_subscript_operator_decl(decl) {
            return;
        }
        let target = clean_type(self.text(type_node));
        push_elem_field(&target, owner, node.span(), out_fields);
    }

    /// Returns `true` if `decl` declares `operator[]`.
    fn is_subscript_operator_decl(&self, decl: AstNode<'_>) -> bool {
        let Some(func_decl) = find_function_declarator(decl) else {
            return false;
        };
        let Some(name_node) = self.declared_name(func_decl) else {
            return false;
        };
        let raw = self.text(name_node).trim();
        raw.strip_prefix("operator")
            .is_some_and(|rest| rest.trim() == "[]")
    }

    /// Lowers a pure virtual member (`virtual bool Valid() const = 0;`) into a bodyless
    /// virtual method: the abstract class declares it and no definition of it runs, so a
    /// call through the abstract type (`Iterator* iter; iter->Next()`) binds to it and
    /// dispatches to the overrides in its subclasses. A pure virtual destructor is skipped:
    /// it must still be defined, and that definition is its node.
    fn pure_virtual(
        &mut self,
        node: AstNode<'_>,
        decl: AstNode<'_>,
        owner: &str,
        tparams: &[String],
    ) {
        let fs = fields();
        let is_pure = node
            .child_by_field_id(fs.default_value)
            .is_some_and(|value| self.text(value).trim() == "0");
        let Some(is_final) = virtual_marker(node, decl, self.src) else {
            return;
        };
        let Some(func_decl) = find_function_declarator(decl) else {
            return;
        };
        let Some(name_node) = self.declared_name(func_decl) else {
            return;
        };
        let name = strip_template_args(&split_scope(self.text(name_node)).1);
        if !is_pure || name.is_empty() || name.starts_with('~') {
            return;
        }
        let (params, arity) = func_decl
            .child_by_field_id(fs.parameters)
            .map_or_default(|list| self.params(list));
        let kind = callable_kind(Some(owner), &name);
        let mut method = Callable::new(
            name,
            kind,
            Some(owner.to_owned()),
            tparams.to_vec(),
            params,
            self.return_type(node, func_decl),
            node.span(),
        )
        .with_arity(arity.is_variadic, arity.optional)
        .with_body(false);
        method.is_virtual = Some(true);
        method.is_final = is_final;
        self.hir.callables.push(method);
    }

    /// Records the default-argument count and default-argument calls of a function prototype.
    fn prototype(&mut self, decl: AstNode<'_>, owner: &str) {
        let Some(func_decl) = find_function_declarator(decl) else {
            return;
        };
        let Some(name_node) = self.declared_name(func_decl) else {
            return;
        };
        let (_scope, base_name) = split_scope(self.text(name_node));
        let name = strip_template_args(&base_name);
        let (params, arity) = func_decl
            .child_by_field_id(fields().parameters)
            .map_or_default(|list| self.params(list));
        if arity.optional > 0 {
            let before = self.hir.calls.len();
            let mut ctx = BodyCtx {
                callable: usize::MAX,
                owner: (!owner.is_empty()).then_some(owner),
                scope: func_decl.span(),
                locals: FxHashSet::default(),
                map_iters: FxHashMap::default(),
                local_types: FxHashMap::default(),
                pair_types: FxHashMap::default(),
                tparams: &[],
            };
            self.walk_default_params(func_decl, &mut ctx);
            let default_calls = self.hir.calls.split_off(before);
            if !default_calls.is_empty() {
                self.proto_default_calls
                    .entry((owner.to_owned(), name.clone(), params.len()))
                    .or_default()
                    .extend(default_calls);
            }
        }
        let _: Option<u32> = self
            .prototypes
            .entry((owner.to_owned(), name))
            .or_default()
            .insert(params.len(), arity.optional);
    }

    /// Returns the default-argument count to record for a definition. In-class and
    /// file-local definitions carry their own defaults (merged with an earlier prototype of
    /// this file), and so do free function templates, which are defined where they are
    /// declared; any other definition may be declared with defaults in a header this file
    /// cannot see, so it accepts every argument count up to its parameter count.
    fn optional_params(
        &self,
        (class_owner, owner): (Option<&str>, Option<&str>),
        name: &str,
        param_count: usize,
        (own_optional, visibility, own_template): (u32, Visibility, bool),
    ) -> u32 {
        if class_owner.is_some() {
            return own_optional;
        }
        let declared = self
            .prototypes
            .get(&(owner.unwrap_or_default().to_owned(), name.to_owned()))
            .and_then(|by_count| by_count.get(&param_count));
        match declared {
            Some(&proto_optional) => proto_optional.max(own_optional),
            None if visibility == Visibility::File || (owner.is_none() && own_template) => {
                own_optional
            }
            None => u32::try_from(param_count).unwrap_or(u32::MAX),
        }
    }

    /// Lowers an `enum` / `enum class` definition.
    fn enumeration(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (name_node, body_node) = two_fields(node, fs.name, fs.body);
        if body_node.is_none() {
            return;
        }
        let Some(name) = name_node else {
            return;
        };
        let raw_name = self.text(name).to_owned();
        let simple = record_base_name(&raw_name);
        let enum_name = self.nested_name(&raw_name, simple);
        self.push_type(TypeDecl::new(
            enum_name,
            TypeKind::Enum,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            node.span(),
        ));
    }

    /// Lowers `using Name = Target;`.
    fn alias(&mut self, node: AstNode<'_>, tparams: &[String]) {
        let fs = fields();
        let (Some(name), Some(target)) = two_fields(node, fs.name, fs.type_) else {
            return;
        };
        let target_ty = clean_type(self.text(target));
        let alias_name = self.text(name).to_owned();
        if target_ty.starts_with("decltype(") {
            let inferred = self.decltype_call_returns(target);
            if !inferred.is_empty() {
                self.push_multi_alias(&alias_name, inferred, tparams, node.span());
                return;
            }
        }
        let refs = type_arg_refs(target, self.src, tparams, &target_ty);
        self.push_alias(&alias_name, target_ty, refs, tparams, node.span());
    }

    /// Infers return type(s) for `using Alias = decltype(func(...));` from same-file
    /// functions named `func` already lowered into `self.hir.callables`.
    fn decltype_call_returns(&self, target: AstNode<'_>) -> Vec<String> {
        let Some(callee) = find_decltype_callee(target, self.src) else {
            return Vec::new();
        };
        let mut returns = Vec::new();
        for callable in &self.hir.callables {
            if callable.name == callee
                && callable.owner_type == self.alias_scope
                && let Some(ret) = callable.return_types.first()
                && !ret.is_empty()
                && !returns.contains(ret)
            {
                returns.push(ret.clone());
            }
        }
        returns
    }

    /// Pushes an alias [`TypeDecl`] targeting one or more SFINAE/overload return types
    /// (such as `using file_ref = decltype(get_file(...));`).
    fn push_multi_alias(
        &mut self,
        name: &str,
        targets: Vec<String>,
        tparams: &[String],
        span: Span,
    ) {
        let alias_target = (targets.len() == 1)
            .then(|| {
                targets
                    .first()
                    .filter(|ty| ty.starts_with("std::"))
                    .cloned()
            })
            .flatten();
        let fields: Vec<Field> = targets
            .into_iter()
            .map(|target| Field::new(None, target, span))
            .collect();
        let decl_name = self
            .alias_scope
            .as_ref()
            .map_or_else(|| name.to_owned(), |owner| format!("{owner}.{name}"));
        self.push_type(TypeDecl::new(
            decl_name,
            TypeKind::Alias,
            tparams.to_vec(),
            fields,
            Vec::new(),
            alias_target,
            span,
        ));
    }

    /// Lowers `typedef Target Name;` (including `typedef struct {...} Name;`).
    fn typedef(&mut self, node: AstNode<'_>, tparams: &[String]) {
        let fs = fields();
        let Some(type_node) = node.child_by_field_id(fs.type_) else {
            return;
        };
        let target = self.specifier_type(type_node, tparams);
        let ks = kinds();
        for_each_named_child(node, |decl| {
            let dk = decl.kind_id();
            if dk != ks.type_identifier && dk != ks.pointer_declarator {
                return;
            }
            let Some(name) = declarator_name(decl, self.src) else {
                return;
            };
            match target.as_deref() {
                Some(ty) if ty != name && !ty.is_empty() => {
                    let refs = type_arg_refs(type_node, self.src, tparams, ty);
                    self.push_alias(&name, ty.to_owned(), refs, tparams, node.span());
                }
                None => {
                    // `typedef struct { ... } Name;`: name the anonymous record.
                    if let Some(body) = type_node.child_by_field_id(fs.body) {
                        let mut fields = Vec::new();
                        self.members(body, &name, tparams, &mut fields);
                        self.push_type(TypeDecl::new(
                            name,
                            TypeKind::Struct,
                            Vec::new(),
                            fields,
                            Vec::new(),
                            None,
                            type_node.span(),
                        ));
                    }
                }
                Some(_) => {}
            }
        });
    }

    /// Pushes an alias [`TypeDecl`].
    ///
    /// The target is recorded as an unnamed (embedded) field rather than `alias_target`: a C++
    /// alias names the very same type, and core member lookup only walks embedded fields, so
    /// this is what lets `memory_buf_t buf; buf.push_back()` reach the target's methods. (Setting
    /// both would emit the alias -> target type edge twice.)
    ///
    /// Member aliases (`using char_type = Char;` inside a class) are named `Owner.alias`: their
    /// bare names (`type`, `value_type`, `mutex_t`, ...) repeat across many classes, and a bare
    /// name would link every field of that name to all of them.
    fn push_alias(
        &mut self,
        name: &str,
        target: String,
        refs: Vec<String>,
        tparams: &[String],
        span: Span,
    ) {
        let elem_ty = std_container_elem_type(&target);
        let alias_target =
            (target.starts_with("std::") || elem_ty.is_some()).then(|| target.clone());
        let mut fields = vec![Field::new(None, target, span)];
        push_refs("", refs, span, &mut fields);
        let decl_name = self
            .alias_scope
            .as_ref()
            .map_or_else(|| name.to_owned(), |owner| format!("{owner}.{name}"));
        if let Some(elem) = elem_ty {
            push_elem_field(&elem, &decl_name, span, &mut fields);
        }
        self.push_type(TypeDecl::new(
            decl_name,
            TypeKind::Alias,
            tparams.to_vec(),
            fields,
            Vec::new(),
            alias_target,
            span,
        ));
    }

    /// Marks a method `final` and virtual from its own specifiers, else from the in-class
    /// declaration of an out-of-line definition in this file; otherwise it keeps the language
    /// default (non-virtual).
    fn mark_virtual(&mut self, callable: usize, node: AstNode<'_>, func_decl: AstNode<'_>) {
        let Some(method) = self.hir.callables.get_mut(callable) else {
            return;
        };
        let marker = virtual_marker(node, func_decl, self.src).or_else(|| {
            let key = (method.owner_type.clone()?, method.name.clone());
            self.virtual_members.get(&key).copied()
        });
        method.is_final = marker.is_some_and(|is_final| is_final);
        method.is_virtual = marker.map(|_| true);
    }

    /// Lowers a function definition (free function, inline or out-of-line method).
    #[expect(
        clippy::too_many_lines,
        reason = "lowers signature, linkage, default args, initializers, and body/try-block in one pass"
    )]
    fn function(&mut self, node: AstNode<'_>, class_owner: Option<&str>, tparams: &[String]) {
        let fs = fields();
        let ks = kinds();
        let (decl_node, body_node) = two_fields(node, fs.declarator, fs.body);
        let Some(func_decl) = decl_node.and_then(find_function_declarator) else {
            return;
        };
        let Some(raw_name) = self.declared_callable_name(func_decl) else {
            return;
        };
        let (scope, base_name) = split_scope(&raw_name);
        let name = strip_template_args(&base_name);
        if name.is_empty() || name.contains(['(', ')', ' ']) && !name.starts_with("operator") {
            return;
        }
        let owner = class_owner
            .map(str::to_owned)
            .or_else(|| self.scope_owner(&scope, tparams))
            .or_else(|| self.isolated_ns().map(str::to_owned));
        if owner.is_none() {
            self.count_free_function(&scope);
        }
        let kind = callable_kind(owner.as_deref(), &name);
        if has_child_kind(node, ks.delete_method_clause) {
            return;
        }
        let (params, arity) = parameter_list(func_decl).map_or_default(|list| self.params(list));
        let (is_static, visibility) = self.linkage(
            node,
            (class_owner, owner.as_deref()),
            scope.is_empty(),
            &name,
        );
        let own_template = self.is_own_template_declaration(node, tparams);
        let optional = self.optional_params(
            (class_owner, owner.as_deref()),
            &name,
            params.len(),
            (arity.optional, visibility, own_template),
        );
        let span = node.span();
        let ret_types = self.return_type(node, func_decl);
        let callable_tparams = if owner.is_some()
            && !tparams.is_empty()
            && self.hir.callables.iter().any(|prev| {
                prev.owner_type == owner
                    && prev.name == name
                    && prev.params.len() == params.len()
                    && prev.return_types == ret_types
                    && prev.type_params == tparams
            }) {
            Vec::new()
        } else {
            tparams.to_vec()
        };
        let callable = self.hir.callables.len();
        self.hir.callables.push(
            Callable::new(
                name.clone(),
                kind,
                owner.clone(),
                callable_tparams,
                params.clone(),
                ret_types,
                span,
            )
            .with_arity(arity.is_variadic, optional)
            .with_static(is_static)
            .with_visibility(visibility),
        );
        self.mark_virtual(callable, node, func_decl);

        let mut ctx = BodyCtx {
            callable,
            owner: owner.as_deref(),
            scope: span,
            locals: FxHashSet::default(),
            map_iters: FxHashMap::default(),
            local_types: FxHashMap::default(),
            pair_types: FxHashMap::default(),
            tparams,
        };
        // Walk default-argument expressions before binding parameters so a parameter named
        // `value` cannot shadow `::ns::value<T>()` in its own default initializer.
        self.walk_default_params(func_decl, &mut ctx);
        if let Some(proto_calls) = self.proto_default_calls.remove(&(
            owner.clone().unwrap_or_default(),
            name,
            params.len(),
        )) {
            for mut proto_call in proto_calls {
                proto_call.enclosing_callable = Some(callable);
                self.hir.calls.push(proto_call);
            }
        }
        self.bind_params(&params, &mut ctx, span);
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.field_initializer_list {
                self.initializers(child, &mut ctx);
            } else if ck == ks.catch_clause && body_node.is_none_or(|body| !body.same_range(child))
            {
                self.walk(child, &mut ctx);
            } else {
                // Other children are handled below.
            }
        });
        if let Some(body) = body_node {
            if body.kind_id() != ks.compound_statement {
                for_each_named_child(body, |child| {
                    if child.kind_id() == ks.field_initializer_list {
                        self.initializers(child, &mut ctx);
                    }
                });
            }
            self.walk(body, &mut ctx);
        } else {
            // Function-try-block (`Foo::Foo() try : base(f()) { ... } catch (...) { ... }`):
            // tree-sitter leaves `body` empty and places the try/catch blocks as direct children.
            for_each_named_child(node, |child| {
                let ck = child.kind_id();
                if ck != ks.field_initializer_list
                    && ck != ks.catch_clause
                    && decl_node.is_none_or(|decl| !decl.same_range(child))
                {
                    for_each_named_child(child, |grand| {
                        if grand.kind_id() == ks.field_initializer_list {
                            self.initializers(grand, &mut ctx);
                        }
                    });
                    self.walk(child, &mut ctx);
                }
            });
        }
    }

    /// Binds a callable's parameters into `ctx.locals` and `self.hir.bindings`.
    fn bind_params(&mut self, params: &[Param], ctx: &mut BodyCtx<'_>, span: Span) {
        for param in params {
            if let Some(param_name) = param.name.as_deref() {
                let _: bool = ctx.locals.insert(param_name.to_owned());
                if !is_placeholder_type(&param.type_name) {
                    let _prev_ty = ctx
                        .local_types
                        .insert(param_name.to_owned(), param.type_name.clone());
                    if let Some(pair) = extract_pair_args(&param.type_name) {
                        let _prev_pair = ctx.pair_types.insert(param_name.to_owned(), pair);
                    }
                    self.hir.bindings.push(Binding::new(
                        escape_local_name(param_name),
                        BindingSource::ExplicitType {
                            type_name: param.type_name.clone(),
                        },
                        Some(ctx.callable),
                        ctx.scope,
                        span,
                    ));
                }
            }
        }
    }

    /// Walks default-argument initializer expressions (`T p = make()`) in a parameter list.
    fn walk_default_params(&mut self, func_decl: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let Some(list) = parameter_list(func_decl) else {
            return;
        };
        let opt_kind = kinds().optional_parameter_declaration;
        let def_field = fields().default_value;
        for_each_named_child(list, |param| {
            if param.kind_id() == opt_kind
                && let Some(default_val) = param.child_by_field_id(def_field)
            {
                self.walk(default_val, ctx);
            }
        });
    }

    /// Returns the raw declared name of a `function_declarator` or `operator_cast`.
    fn declared_callable_name(&self, func_decl: AstNode<'_>) -> Option<String> {
        if func_decl.kind_id() == kinds().operator_cast {
            let raw = self.text(func_decl);
            let head = raw.split('(').next().unwrap_or(raw).trim();
            return (!head.is_empty()).then(|| head.to_owned());
        }
        self.declared_name(func_decl)
            .map(|name_node| self.text(name_node).to_owned())
    }

    /// The class of an out-of-line definition (`MemTable::KeyComparator::operator()`), named
    /// as its declaration is (`MemTable.KeyComparator`): the last scope segment, unless it is a
    /// namespace this file opens, with its enclosing classes.
    fn scope_owner(&self, scope: &[String], tparams: &[String]) -> Option<String> {
        let seg = scope.last().filter(|seg| {
            let bare = strip_template_args(seg);
            !bare.is_empty() && !self.namespaces.contains(&bare)
        })?;
        let owner = record_name(seg, tparams);
        let outer = scope
            .get(..scope.len().saturating_sub(1))
            .unwrap_or_default();
        Some(
            self.enclosing_records(outer)
                .map_or_else(|| owner.clone(), |path| format!("{path}.{owner}")),
        )
    }

    /// Returns `true` if `node` is a function template definition that is its own first
    /// declaration: one without a definition macro (`SAMPLE_INLINE`, `FMT_FUNC`) right
    /// before it, which marks the out-of-line definition of a template declared elsewhere.
    fn is_own_template_declaration(&self, node: AstNode<'_>, tparams: &[String]) -> bool {
        if tparams.is_empty() {
            return false;
        }
        let start = node.start_byte();
        !self.definition_marks.iter().any(|&mark| {
            mark <= start
                && self
                    .src
                    .get(mark..start)
                    .is_some_and(|gap| gap.trim().is_empty())
        })
    }

    /// Returns the name node of a function declarator. A name that tree-sitter recovered as
    /// a qualified name with a missing `::` is unwrapped: in `local block_state f(...)` (a
    /// macro, a type, then the name) the type becomes the "scope" of `f`.
    fn declared_name<'tree>(&self, func_decl: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let fs = fields();
        let ks = kinds();
        let mut name = func_decl.child_by_field_id(fs.declarator)?;
        // `int (f)(void)`: the parentheses keep a function-like macro `f` from expanding.
        while name.kind_id() == ks.parenthesized_declarator {
            name = name.named_child(0)?;
        }
        while name.kind_id() == ks.qualified_identifier && !self.text(name).contains("::") {
            let Some(inner) = name.child_by_field_id(fs.name) else {
                break;
            };
            name = inner;
        }
        Some(name)
    }

    /// Records an object-like `#define alias target` macro whose replacement is a single
    /// plain identifier so bare calls to `alias(...)` in the same file resolve to `target(...)`.
    fn object_macro(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (Some(name_node), Some(value_node)) = two_fields(node, fs.name, fs.value) else {
            return;
        };
        let alias = name_node.text(self.src).trim();
        let raw_val = value_node.text(self.src).trim();
        let target = raw_val
            .split("//")
            .next()
            .unwrap_or(raw_val)
            .split("/*")
            .next()
            .unwrap_or(raw_val)
            .trim();
        if alias.is_empty()
            || target.is_empty()
            || alias == target
            || macros::is_all_caps_macro(target)
            || is_placeholder_type(target)
            || crate::is_builtin_function(target)
            || !target
                .bytes()
                .next()
                .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
            || !target
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            || matches!(
                target,
                "true" | "false" | "nullptr" | "NULL" | "inline" | "static" | "extern" | "const"
            )
        {
            return;
        }
        let targets = self
            .object_macro_aliases
            .entry(alias.to_owned())
            .or_default();
        if !targets.iter().any(|existing| existing == target) {
            targets.push(target.to_owned());
        }
    }

    /// Lowers a function-like macro (`#define CHECK(x) ...`) into a free function, so its
    /// invocations link to the definition. A macro defined in a source file is visible only
    /// there. `ALL_CAPS_MACRO`s are lowered when they are not attribute macros and their
    /// body actually invokes a callable (e.g. `FLUSH_BLOCK` in zlib), skipping trivial
    /// value/shim macros (`#define LIB_CHECK(x) (x)`).
    fn function_macro(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (Some(name_node), Some(list), value_node) =
            three_fields(node, fs.name, fs.parameters, fs.value)
        else {
            return;
        };
        let macro_name = self.text(name_node).to_owned();
        if macros::is_all_caps_macro(&macro_name) {
            let has_call = !macros::is_attribute_macro(&macro_name)
                && value_node.is_some_and(|val| macro_body_has_call(self.text(val)));
            if !has_call {
                return;
            }
        }
        let ident_kind = kinds().identifier;
        let mut params = Vec::new();
        for_each_named_child(list, |param| {
            if param.kind_id() == ident_kind {
                params.push(Param::new(Some(self.text(param).to_owned()), String::new()));
            }
        });
        let is_variadic = self.text(list).contains("...");
        let visibility = if self.is_header {
            Visibility::Unknown
        } else {
            Visibility::File
        };
        if let Some(value) = value_node {
            self.macro_bodies.push((
                (node.start_byte(), value.start_byte(), value.end_byte()),
                self.hir.callables.len(),
                params
                    .iter()
                    .filter_map(|param| param.name.clone())
                    .collect(),
            ));
        }
        let _: bool = self.defined_macros.insert(macro_name.clone());
        let count = self.macro_counts.entry(macro_name.clone()).or_insert(0);
        *count = count.saturating_add(1);
        self.hir.callables.push(
            Callable::new(
                macro_name,
                CallableKind::Function,
                None,
                Vec::new(),
                params,
                Vec::new(),
                node.span(),
            )
            .with_arity(is_variadic, 0)
            .with_visibility(visibility),
        );
    }

    /// Lowers the calls in function-like macro bodies, re-parsed as function bodies by
    /// [`macros::body_source`]: a macro's expansion makes the calls its body spells.
    fn macro_calls(&mut self, root: AstNode<'_>) {
        let body_field = fields().body;
        let bodies = mem::take(&mut self.macro_bodies);
        for_each_named_child(root, |def| {
            let start = def.start_byte();
            let (Some(body), Some((_range, callable, params))) = (
                def.child_by_field_id(body_field),
                bodies
                    .iter()
                    .find(|((define, value, _end), ..)| (*define..*value).contains(&start)),
            ) else {
                return;
            };
            let mut ctx = BodyCtx {
                callable: *callable,
                owner: None,
                scope: def.span(),
                locals: params.iter().cloned().collect(),
                map_iters: FxHashMap::default(),
                local_types: FxHashMap::default(),
                pair_types: FxHashMap::default(),
                tparams: &[],
            };
            let first = self.hir.calls.len();
            self.walk(body, &mut ctx);
            if def.has_error() {
                // A body that is not an expression (`l_castS2U(v1) op l_castS2U(v2)`,
                // `"" s`) miscounts its arguments.
                for call in self.hir.calls.iter_mut().skip(first) {
                    call.arg_count = None;
                }
            }
        });
    }

    /// Counts a free function towards its innermost namespace (the file's package).
    fn count_free_function(&mut self, scope: &[String]) {
        let ns = scope
            .last()
            .map(|seg| strip_template_args(seg))
            .or_else(|| self.ns_stack.last().cloned());
        if let Some(ns_name) = ns {
            let count = self.ns_counts.entry(ns_name).or_insert(0);
            *count = count.saturating_add(1);
        }
    }

    /// Returns whether a function definition is a static member, and its visibility: `static`
    /// free functions of a source file and anything in an anonymous namespace are file-local.
    fn linkage(
        &self,
        node: AstNode<'_>,
        (class_owner, owner): (Option<&str>, Option<&str>),
        unscoped: bool,
        name: &str,
    ) -> (bool, Visibility) {
        let declared_static = has_storage_class(node, self.src, "static");
        let is_static = owner.is_some_and(|own| {
            (class_owner.is_some() && declared_static)
                || self
                    .static_members
                    .contains(&(own.to_owned(), name.to_owned()))
        });
        let file_local = self.in_anon_ns
            || (owner.is_none()
                && unscoped
                && !self.is_header
                && (declared_static || self.is_guarded_tu));
        let visibility = if file_local {
            Visibility::File
        } else {
            Visibility::Unknown
        };
        (is_static, visibility)
    }

    /// Lowers a parameter list (`(void)` is empty) and its arity shape.
    fn params(&self, list: AstNode<'_>) -> (Vec<Param>, Arity) {
        let ks = kinds();
        let fs = fields();
        let mut out = Vec::new();
        let mut arity = Arity::default();
        // A C `...` is an anonymous token after the last named parameter.
        let list_end = list.end_byte();
        let mut tail_start = list.start_byte();
        for_each_named_child(list, |param| {
            tail_start = param.end_byte();
            let pk = param.kind_id();
            if pk == ks.variadic_parameter_declaration {
                arity.is_variadic = true;
            } else if pk == ks.optional_parameter_declaration {
                arity.optional = arity.optional.saturating_add(1);
            } else if pk == ks.parameter_declaration {
                // Plain parameter.
            } else {
                return;
            }
            let (Some(type_node), decl) = two_fields(param, fs.type_, fs.declarator) else {
                return;
            };
            let name = decl.and_then(|decl_node| declarator_name(decl_node, self.src));
            let type_name = clean_type(self.text(type_node));
            if name.is_none() && type_name == "void" && decl.is_none() {
                return;
            }
            out.push(Param::new(name, type_name));
        });
        if !arity.is_variadic {
            arity.is_variadic = self
                .src
                .get(tail_start..list_end)
                .is_some_and(|tail| tail.contains("..."));
        }
        (out, arity)
    }

    /// Returns the cleaned return type (honouring `auto f() -> T` and conversion operators).
    fn return_type(&self, node: AstNode<'_>, func_decl: AstNode<'_>) -> Vec<String> {
        let fs = fields();
        let ks = kinds();
        let mut ty = node
            .child_by_field_id(fs.type_)
            .map_or_default(|ty_node| clean_type(self.text(ty_node)));
        if ty.is_empty() && func_decl.kind_id() == ks.operator_cast {
            ty = func_decl
                .child_by_field_id(fs.type_)
                .map_or_default(|ty_node| clean_type(self.text(ty_node)));
        }
        if ty == "auto" || ty == "decltype(auto)" {
            ty.clear();
            for_each_named_child(func_decl, |child| {
                if child.kind_id() == ks.trailing_return_type {
                    ty = clean_type(self.text(child).trim_start_matches("->"));
                }
            });
        }
        if ty.is_empty() || is_placeholder_type(&ty) {
            Vec::new()
        } else {
            vec![ty]
        }
    }

    /// Lowers a constructor's member/base initializer list.
    fn initializers(&mut self, list: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let ks = kinds();
        for_each_named_child(list, |init| {
            if init.kind_id() != ks.field_initializer {
                return;
            }
            let mut first = None;
            let mut second = None;
            let mut idx = 0_usize;
            for_each_named_child(init, |child| {
                if idx == 0 {
                    first = Some(child);
                } else if idx == 1 {
                    second = Some(child);
                } else {
                    // Further children walked below.
                }
                idx = idx.saturating_add(1);
            });
            if let Some(target) = first {
                let tk = target.kind_id();
                if tk == ks.template_method
                    || tk == ks.qualified_field_identifier
                    || tk == ks.type_identifier
                    || (tk == ks.field_identifier && self.is_base_or_self(ctx.owner, target))
                {
                    // Base-class (or delegating) constructor call.
                    let raw = self.text(target);
                    let (_scope, base) = split_scope(raw);
                    let callee = strip_template_args(&base);
                    if !callee.is_empty() {
                        let mut call = CallSite::new(
                            callee,
                            None,
                            Vec::new(),
                            Some(ctx.callable),
                            init.span(),
                        );
                        if let Some(count) = second
                            .filter(|args| {
                                let ak = args.kind_id();
                                ak == ks.argument_list || ak == ks.initializer_list
                            })
                            .and_then(|args| argument_count(args, self.src))
                        {
                            call = call.with_arg_count(count);
                        }
                        self.hir.calls.push(call);
                    }
                }
            }
            let mut is_first = true;
            for_each_named_child(init, |arg| {
                if is_first {
                    is_first = false;
                    return;
                }
                self.walk(arg, ctx);
            });
        });
    }

    /// Returns `true` if the initializer target `name` (`: exception(msg)` or delegating
    /// `: logger(...)`) names a base class of `owner` or `owner` itself rather than a field.
    fn is_base_or_self(&self, owner: Option<&str>, name: AstNode<'_>) -> bool {
        let Some(own) = owner else {
            return false;
        };
        let target = self.text(name);
        let own_simple = own
            .rsplit('.')
            .next()
            .map(|seg| seg.split('$').next().unwrap_or(seg));
        own_simple == Some(target)
            || self
                .record_bases
                .get(own)
                .is_some_and(|bases| bases.contains(target))
    }

    /// Recursively walks a function body, emitting calls and bindings.
    fn walk(&mut self, node: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor, ctx);
    }

    /// Walks the subtree focused by `cursor`, restoring `cursor` to that node on exit.
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>, ctx: &mut BodyCtx<'_>) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.using_declaration || kind == ks.using_directive {
            self.using_declaration(node, false);
            return;
        }
        if ks.is_walk_leaf(kind) {
            return;
        }
        if kind == ks.call_expression {
            self.call(node, ctx);
            return;
        }
        if kind == ks.declaration {
            self.local(node, ctx);
        } else if kind == ks.for_range_loop {
            self.range_for(node, ctx);
        } else if kind == ks.catch_clause {
            self.catch_param(node, ctx);
        } else if kind == ks.alias_declaration {
            // Block-scoped `using uchar = unsigned char;`.
            let fs = fields();
            let (name_node, type_desc) = two_fields(node, fs.name, fs.type_);
            if let Some(name) = name_node {
                let alias = self.text(name).to_owned();
                let _: bool = ctx.locals.insert(alias.clone());
                if let Some(target) = type_desc
                    .and_then(|desc| desc.child_by_field_id(fs.type_))
                    .filter(|ty| {
                        let tk = ty.kind_id();
                        tk == ks.type_identifier
                            || tk == ks.qualified_identifier
                            || tk == ks.template_type
                    })
                {
                    let target_ty = clean_type(self.text(target));
                    let (scope, base) = split_scope(&target_ty);
                    let head = scope.first().unwrap_or(&base);
                    if !ctx.tparams.contains(&strip_template_args(head)) {
                        self.local_aliases.push((ctx.callable, alias, target_ty));
                    }
                }
            }
        } else if kind == ks.lambda_expression {
            self.lambda_params(node, ctx);
        } else if (kind == ks.class_specifier
            || kind == ks.struct_specifier
            || kind == ks.union_specifier)
            && node.child_by_field_id(fields().body).is_some()
        {
            let record_kind = if kind == ks.class_specifier {
                TypeKind::Class
            } else {
                TypeKind::Struct
            };
            self.local_record(node, record_kind, ctx);
            return;
        } else if kind == ks.new_expression {
            let fs = fields();
            let (decl_node, ty_opt, args_node) =
                three_fields(node, fs.declarator, fs.type_, fs.arguments);
            if decl_node.is_none()
                && let Some(type_node) = ty_opt
            {
                let arg_count = args_node.map_or(Some(0), |args| argument_count(args, self.src));
                self.construct(type_node, arg_count, node.span(), ctx, false);
            }
        } else {
            // Recurse into children below.
        }
        for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor, ctx));
    }

    /// Returns the `$`-prefix derived from the enclosing callable for function-local records.
    fn local_record_prefix(&self, callable_idx: usize) -> String {
        self.hir.callables.get(callable_idx).map_or_else(
            || "local".to_owned(),
            |callable| {
                callable.owner_type.as_deref().map_or_else(
                    || callable.name.clone(),
                    |own| format!("{}_{}", own.replace('.', "_"), callable.name),
                )
            },
        )
    }

    /// Lowers a function-local class/struct (`struct LogReporter : public Reporter { ... };`
    /// or anonymous `struct { void operator()(...) { ... } } enter_state;`) under a unique
    /// `$`-scoped name so its methods, overrides, and fields are extracted without colliding
    /// with same-named classes in other functions or shadowing workspace types.
    fn local_record(&mut self, node: AstNode<'_>, kind: TypeKind, ctx: &mut BodyCtx<'_>) {
        let fs = fields();
        let (name_opt, body_node) = two_fields(node, fs.name, fs.body);
        let Some(body) = body_node else {
            return;
        };
        let (simple, is_anon) = match name_opt {
            Some(name_node) => (record_name(self.text(name_node), ctx.tparams), false),
            None => (format!("anon_{}", node.start_line()), true),
        };
        if simple.is_empty() {
            return;
        }
        if !is_anon {
            let _: bool = ctx.locals.insert(simple.clone());
        }
        let enclosing = self.local_record_prefix(ctx.callable);
        let scoped_name = format!("{enclosing}${simple}");
        let ks = kinds();
        let mut fields = Vec::new();
        for_each_named_child(node, |clause| {
            if clause.kind_id() != ks.base_class_clause {
                return;
            }
            for_each_named_child(clause, |base| {
                let bk = base.kind_id();
                if bk == ks.type_identifier
                    || bk == ks.qualified_identifier
                    || bk == ks.template_type
                {
                    let base_ty = clean_type(self.text(base));
                    let (_scope, bare) = split_scope(&base_ty);
                    let _: bool = self
                        .record_bases
                        .entry(scoped_name.clone())
                        .or_default()
                        .insert(strip_template_args(&bare));
                    let refs = type_arg_refs(base, self.src, ctx.tparams, &base_ty);
                    let base_span = base.span();
                    if !ctx.tparams.contains(&base_ty) {
                        fields.push(Field::new(None, base_ty, base_span));
                    }
                    push_refs("", refs, base_span, &mut fields);
                }
            });
        });
        let outer = self.record_scope.replace(scoped_name.clone());
        self.members(body, &scoped_name, ctx.tparams, &mut fields);
        self.record_scope = outer;
        if !is_anon {
            self.local_aliases
                .push((ctx.callable, simple, scoped_name.clone()));
        }
        self.push_type(TypeDecl::new(
            scoped_name,
            kind,
            ctx.tparams.to_vec(),
            fields,
            Vec::new(),
            None,
            node.span(),
        ));
    }

    /// Records lambda parameters as locals.
    fn lambda_params(&mut self, node: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let fs = fields();
        let Some(list) = node
            .child_by_field_id(fs.declarator)
            .and_then(|decl| decl.child_by_field_id(fs.parameters))
        else {
            return;
        };
        let node_span = node.span();
        for param in self.params(list).0 {
            if let Some(param_name) = param.name {
                if !is_placeholder_type(&param.type_name) {
                    let _prev_ty = ctx
                        .local_types
                        .insert(param_name.clone(), param.type_name.clone());
                    if let Some(pair) = extract_pair_args(&param.type_name) {
                        let _prev_pair = ctx.pair_types.insert(param_name.clone(), pair);
                    }
                    self.hir.bindings.push(Binding::new(
                        param_name.clone(),
                        BindingSource::ExplicitType {
                            type_name: param.type_name,
                        },
                        Some(ctx.callable),
                        node_span,
                        node_span,
                    ));
                }
                let _: bool = ctx.locals.insert(param_name);
            }
        }
    }

    /// Records `catch (const T& exc)` exception parameters as locals.
    fn catch_param(&mut self, node: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let Some(list) = node.child_by_field_id(fields().parameters) else {
            return;
        };
        let node_span = node.span();
        let list_span = list.span();
        for param in self.params(list).0 {
            if let Some(param_name) = param.name {
                if !is_placeholder_type(&param.type_name) {
                    let _prev_ty = ctx
                        .local_types
                        .insert(param_name.clone(), param.type_name.clone());
                    if let Some(pair) = extract_pair_args(&param.type_name) {
                        let _prev_pair = ctx.pair_types.insert(param_name.clone(), pair);
                    }
                    self.hir.bindings.push(Binding::new(
                        param_name.clone(),
                        BindingSource::ExplicitType {
                            type_name: param.type_name,
                        },
                        Some(ctx.callable),
                        node_span,
                        list_span,
                    ));
                }
                let _: bool = ctx.locals.insert(param_name);
            }
        }
    }

    /// Lowers one call expression.
    fn call(&mut self, node: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let fs = fields();
        let (Some(func), args_node) = two_fields(node, fs.function, fs.arguments) else {
            return;
        };
        let span = node.span();
        let arg_count = args_node.and_then(|args| argument_count(args, self.src));
        let site = Site {
            span,
            arg_count,
            is_path: false,
            was_qualified: false,
            callbacks: Vec::new(),
            soft: false,
        };
        let ks = kinds();
        let fk = func.kind_id();
        if fk == ks.identifier {
            let name = self.text(func).to_owned();
            if is_posix_wrapper_macro(&name) {
                if let Some(args) = args_node {
                    self.walk_posix_wrapper_args(args, ctx);
                }
                return;
            }
            let callbacks =
                if self.defined_macros.contains(&name) || macros::is_all_caps_macro(&name) {
                    args_node.map_or_default(|args| self.callback_args(args, ctx))
                } else {
                    Vec::new()
                };
            if !ctx.locals.contains(&name)
                && !ctx.tparams.contains(&name)
                && let Some(qual) = self.using_decls.get(&name).cloned()
            {
                let using_site = Site {
                    is_path: true,
                    was_qualified: true,
                    callbacks,
                    ..site
                };
                self.push_call(name, Some(qual), Vec::new(), ctx, using_site);
            } else {
                let id_site = Site { callbacks, ..site };
                self.push_call(name, None, Vec::new(), ctx, id_site);
            }
        } else if fk == ks.template_function {
            let (name, args) = self.template_name(func);
            if !ctx.locals.contains(&name)
                && !ctx.tparams.contains(&name)
                && let Some(qual) = self.using_decls.get(&name).cloned()
            {
                let using_site = Site {
                    is_path: true,
                    was_qualified: true,
                    ..site
                };
                self.push_call(name, Some(qual), args, ctx, using_site);
            } else {
                self.push_call(name, None, args, ctx, site);
            }
        } else if fk == ks.qualified_identifier {
            let raw = self.text(func).to_owned();
            let (scope, base) = split_scope(&raw);
            let (name, args) = split_template_call(&base);
            let qualifier: Vec<String> = scope
                .iter()
                .map(|seg| strip_template_args(seg))
                .filter(|seg| !seg.is_empty())
                .collect();
            if !(raw.starts_with("::") && qualifier.is_empty() && crate::is_builtin_function(&name))
            {
                let qual = self.qualified_call_receiver(&qualifier, ctx);
                let path_site = Site {
                    span: site.span,
                    arg_count: site.arg_count,
                    is_path: qual.is_some(),
                    was_qualified: true,
                    callbacks: site.callbacks,
                    soft: site.soft,
                };
                self.push_call(name, qual, args, ctx, path_site);
            }
        } else if fk == ks.field_expression {
            self.field_call(func, ctx, site);
        } else {
            self.walk(func, ctx);
        }
        if let Some(args) = args_node {
            self.walk(args, ctx);
        }
    }

    /// Lowers a member call expression (`recv.m()`, `this->Base::m()`, `recv->m<T>()`).
    fn field_call(&mut self, func: AstNode<'_>, ctx: &mut BodyCtx<'_>, site: Site) {
        let fs = fields();
        let (Some(recv), Some(field)) = two_fields(func, fs.argument, fs.field) else {
            return;
        };
        let field_text = self.text(field);
        let (scope, base) = split_scope(field_text);
        if scope.is_empty() {
            let (name, args) = if field.kind_id() == kinds().template_method {
                self.template_name(field)
            } else {
                (strip_template_args(field_text), Vec::new())
            };
            let qualifier = self.receiver(recv, ctx);
            self.push_call(name, Some(qualifier), args, ctx, site);
        } else {
            let (name, args) = split_template_call(&base);
            let stripped: Vec<String> = scope
                .iter()
                .map(|seg| strip_template_args(seg))
                .filter(|seg| !seg.is_empty())
                .collect();
            let qual = self
                .qualified_call_receiver(&stripped, ctx)
                .or_else(|| stripped.last().cloned());
            let qual_site = Site {
                is_path: qual.is_some(),
                was_qualified: true,
                ..site
            };
            self.push_call(name, qual, args, ctx, qual_site);
        }
        self.walk(recv, ctx);
    }

    /// Collects bare identifier arguments that may name workspace callback functions (such as
    /// `luaV_fastget(t, k, res, luaH_get, tag)` or `table_cache_->Get(..., SaveValue)`).
    fn callback_args(&self, args: AstNode<'_>, ctx: &BodyCtx<'_>) -> Vec<String> {
        let ident_kind = kinds().identifier;
        let mut out = Vec::new();
        for_each_named_child(args, |arg| {
            if arg.kind_id() != ident_kind {
                return;
            }
            let ident = self.text(arg);
            if !ident.is_empty()
                && !ctx.locals.contains(ident)
                && !self.globals.contains(ident)
                && !ctx.tparams.iter().any(|param| param == ident)
                && !is_placeholder_type(ident)
                && !macros::is_all_caps_macro(ident)
                && !crate::is_builtin_function(ident)
                && !matches!(ident, "nullptr" | "NULL" | "true" | "false")
            {
                out.push(ident.to_owned());
            }
        });
        out
    }

    /// Splits a `template_function` / `template_method` node into name and type args.
    fn template_name(&self, node: AstNode<'_>) -> (String, Vec<String>) {
        let fs = fields();
        let (name_node, args_node) = two_fields(node, fs.name, fs.arguments);
        let name = name_node.map_or_default(|n| self.text(n).to_owned());
        let mut args = Vec::new();
        if let Some(list) = args_node {
            for_each_named_child(list, |arg| args.push(clean_type(self.text(arg))));
        }
        (name, args)
    }

    /// Pushes a call site when the callee is a plausible identifier.
    fn push_call(
        &mut self,
        callee: String,
        qualifier: Option<String>,
        type_args: Vec<String>,
        ctx: &BodyCtx<'_>,
        site: Site,
    ) {
        if callee.is_empty() || !callee.chars().all(|ch| ch.is_alphanumeric() || ch == '_') {
            return;
        }
        let mut soft_macro = site.soft;
        if qualifier.is_none() {
            if ctx.tparams.contains(&callee)
                || (!site.was_qualified && ctx.locals.contains(&callee))
                || is_placeholder_type(&callee)
            {
                // `T(x)` conversions, `int(x)` casts, conversions to local type aliases and
                // invocations of callable params/locals (`f(x)`, `vis(arg)`) have no static target.
                return;
            }
            if !self.defined_macros.contains(&callee)
                && !self
                    .hir
                    .callables
                    .iter()
                    .any(|callable| callable.owner_type.is_none() && callable.name == callee)
                && let Some(targets) = self.object_macro_aliases.get(&callee).cloned()
            {
                for target in targets {
                    let mut call = CallSite::new(
                        target,
                        None,
                        type_args.clone(),
                        Some(ctx.callable),
                        site.span,
                    )
                    .with_path_qualifier(site.is_path);
                    call.callback_args.clone_from(&site.callbacks);
                    if let Some(count) = site.arg_count {
                        call = call.with_arg_count(count);
                    }
                    self.hir.calls.push(call);
                }
                return;
            }
            if macros::is_all_caps_macro(&callee) && !self.defined_macros.contains(&callee) {
                if macros::is_attribute_macro(&callee) {
                    return;
                }
                // Cross-file function-like macro (e.g. `GT_OFF(x)` defined in an included header):
                // emit as a soft function reference so it resolves when defined in an included
                // header and is silently dropped when it is an unknown or trivial macro.
                soft_macro = true;
            }
        }
        let mut call = CallSite::new(callee, qualifier, type_args, Some(ctx.callable), site.span)
            .with_path_qualifier(site.is_path)
            .with_function_reference(soft_macro);
        call.callback_args = site.callbacks;
        if let Some(count) = site.arg_count {
            call = call.with_arg_count(count);
        }
        self.hir.calls.push(call);
    }

    /// Renders a receiver expression as a dotted chain the core can type.
    fn receiver(&self, node: AstNode<'_>, ctx: &BodyCtx<'_>) -> String {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.this_kw {
            "this".to_owned()
        } else if kind == ks.identifier {
            let name = self.text(node);
            // An identifier used as a value is never a namespace (those are `ns::`), so
            // inside a method an unknown name is an implicit member (`fmt.format()` on the
            // `formatter<V> fmt;` field).
            if ctx.locals.contains(name) {
                escape_local_name(name)
            } else if ctx.owner.is_some() && !self.globals.contains(name) {
                format!("this.{name}")
            } else {
                name.to_owned()
            }
        } else if kind == ks.field_expression {
            let (arg_node, field_opt) = two_fields(node, fs.argument, fs.field);
            let field =
                field_opt.map_or_default(|field_node| strip_template_args(self.text(field_node)));
            if let Some(arg) = arg_node
                && arg.kind_id() == ks.identifier
                && let Some((first_ty, second_ty)) = ctx.pair_types.get(self.text(arg))
            {
                if field == "first" && !is_placeholder_type(first_ty) {
                    return first_ty.clone();
                }
                if field == "second" && !is_placeholder_type(second_ty) {
                    return second_ty.clone();
                }
            }
            if field == "second"
                && let Some(arg) = arg_node
                && arg.kind_id() == ks.identifier
                && let Some(collection) = ctx.map_iters.get(self.text(arg))
            {
                return format!("{collection}[0]");
            }
            let base = arg_node.map_or_default(|arg| self.receiver(arg, ctx));
            format!("{base}.{field}")
        } else if kind == ks.subscript_expression {
            let (arg_node, indices_node, index_node) =
                three_fields(node, fs.argument, fs.indices, fs.index);
            let base = arg_node.map_or_default(|arg| self.receiver(arg, ctx));
            let index = indices_node
                .or(index_node)
                .map_or_else(|| "[]".to_owned(), |idx_node| compact(self.text(idx_node)));
            if index.starts_with('[') {
                format!("{base}{index}")
            } else {
                format!("{base}[{index}]")
            }
        } else if kind == ks.call_expression {
            self.receiver_call(node, ctx)
        } else if kind == ks.parenthesized_expression || kind == ks.pointer_expression {
            node.named_child(node.named_child_count().saturating_sub(1))
                .map_or_default(|inner| self.receiver(inner, ctx))
        } else if kind == ks.cast_expression {
            node.child_by_field_id(fs.type_)
                .map_or_default(|ty| clean_type(self.text(ty)))
        } else {
            compact(&self.text(node).replace("->", "."))
        }
    }

    /// Renders a call used inside a receiver chain (`a.b<T>(x)` -> `"a.b<T>(_)"`).
    fn receiver_call(&self, node: AstNode<'_>, ctx: &BodyCtx<'_>) -> String {
        let fs = fields();
        let ks = kinds();
        let (Some(func), args_node) = two_fields(node, fs.function, fs.arguments) else {
            return String::new();
        };
        let arg_count = args_node.and_then(|args| argument_count(args, self.src));
        let args_str = render_call_args(arg_count);
        let fk = func.kind_id();
        if fk == ks.field_expression {
            let (recv_node, field_node) = two_fields(func, fs.argument, fs.field);
            let base = recv_node.map_or_default(|arg| self.receiver(arg, ctx));
            let (field_name, field_targs) = field_node.map_or_else(
                || (String::new(), Vec::new()),
                |field| {
                    if field.kind_id() == ks.template_method {
                        self.template_name(field)
                    } else {
                        split_template_call(&split_scope(self.text(field)).1)
                    }
                },
            );
            if matches!(field_name.as_str(), "lock" | "get" | "value") && arg_count == Some(0) {
                return base;
            }
            if (matches!(field_name.as_str(), "front" | "back") && arg_count == Some(0))
                || (field_name == "at" && arg_count == Some(1))
            {
                return format!("{base}[0]");
            }
            if field_targs.is_empty() {
                format!("{base}.{field_name}{args_str}")
            } else {
                format!("{base}.{field_name}<{}>{args_str}", field_targs.join(", "))
            }
        } else if fk == ks.template_function {
            let (name, args) = self.template_name(func);
            cast_target(&name, &args).map_or_else(
                || {
                    if args.is_empty() {
                        format!("{name}{args_str}")
                    } else {
                        format!("{name}<{}>{args_str}", args.join(", "))
                    }
                },
                |target| self.resolve_cast_target(target, ctx.owner),
            )
        } else if fk == ks.qualified_identifier {
            let raw = self.text(func);
            let (scope, base) = split_scope(raw);
            let (name, args) = split_template_call(&base);
            if let Some(target) = cast_target(&name, &args) {
                return self.resolve_cast_target(target, ctx.owner);
            }
            if scope.last().map(String::as_str) == Some("std")
                && matches!(name.as_str(), "move" | "forward")
                && let Some(args_n) = args_node
                && args_n.named_child_count() == 1
                && let Some(arg0) = args_n.named_child(0)
            {
                return self.receiver(arg0, ctx);
            }
            let mut parts: Vec<String> = if scope.first().map(String::as_str) == Some("std") {
                scope.iter().map(|seg| strip_template_args(seg)).collect()
            } else {
                scope
                    .iter()
                    .map(|seg| strip_template_args(seg))
                    .skip_while(|seg| self.is_known_namespace(seg))
                    .collect()
            };
            if args.is_empty() {
                parts.push(format!("{name}{args_str}"));
            } else {
                parts.push(format!("{name}<{}>{args_str}", args.join(", ")));
            }
            parts.join("::")
        } else {
            format!("{}{args_str}", compact(&self.text(func).replace("->", ".")))
        }
    }

    /// Lowers a local `declaration` into bindings.
    fn local(&mut self, node: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let fs = fields();
        let ks = kinds();
        let (Some(type_node), cond_value) = two_fields(node, fs.type_, fs.value) else {
            return;
        };
        let tk = type_node.kind_id();
        let declared = if (tk == ks.class_specifier
            || tk == ks.struct_specifier
            || tk == ks.union_specifier)
            && {
                let (name_node, body_node) = two_fields(type_node, fs.name, fs.body);
                body_node.is_some() && name_node.is_none()
            } {
            format!(
                "{}$anon_{}",
                self.local_record_prefix(ctx.callable),
                type_node.start_line()
            )
        } else {
            clean_type(self.text(type_node))
        };
        let is_extern = has_storage_class(node, self.src, "extern");
        for_each_named_child(node, |decl| {
            if cond_value.is_some_and(|val| val.same_range(decl)) {
                return;
            }
            let dk = decl.kind_id();
            let (target, value) = if dk == ks.init_declarator {
                two_fields(decl, fs.declarator, fs.value)
            } else if dk == ks.identifier
                || dk == ks.pointer_declarator
                || dk == ks.reference_declarator
                || dk == ks.array_declarator
            {
                // `if (auto x = expr)` puts `value` directly on the condition `declaration`.
                (Some(decl), cond_value)
            } else if dk == ks.function_declarator {
                // Most-vexing parse: `logger l(name, sink);` is an object construction.
                (decl.child_by_field_id(fs.declarator), None)
            } else {
                return;
            };
            let Some(name) = target.and_then(|tgt| declarator_name(tgt, self.src)) else {
                return;
            };
            let source = if is_placeholder_type(&declared) {
                if let Some(val) = value
                    && let Some(collection) = self.find_call_collection(val, ctx)
                {
                    let _prev = ctx.map_iters.insert(name.clone(), collection);
                }
                value.and_then(|val| self.value_source(val, ctx))
            } else {
                let _prev_ty = ctx.local_types.insert(name.clone(), declared.clone());
                if let Some(pair) = extract_pair_args(&declared) {
                    let _prev_pair = ctx.pair_types.insert(name.clone(), pair);
                }
                Some(BindingSource::ExplicitType {
                    type_name: declared.clone(),
                })
            };
            if let Some(src) = source {
                self.hir.bindings.push(Binding::new(
                    escape_local_name(&name),
                    src,
                    Some(ctx.callable),
                    ctx.scope,
                    decl.span(),
                ));
            }
            if !is_extern {
                self.construction(type_node, decl, value, ctx);
            }
            let _: bool = ctx.locals.insert(name);
        });
    }

    /// Emits the constructor call of a by-value local: `Foo x(a, b)`, `Foo x{a}`, the
    /// most-vexing-parse `Foo x(a)`, or default construction `Foo x;` (emitted as a soft
    /// reference so workspace classes with a 0-arg constructor resolve while C structs and
    /// external handles without constructors are silently dropped).
    fn construction(
        &mut self,
        type_node: AstNode<'_>,
        decl: AstNode<'_>,
        value: Option<AstNode<'_>>,
        ctx: &BodyCtx<'_>,
    ) {
        let ks = kinds();
        let dk = decl.kind_id();
        let (arg_count, soft) = if dk == ks.init_declarator {
            let Some(args) = value.filter(|val| {
                let vk = val.kind_id();
                vk == ks.argument_list || vk == ks.initializer_list
            }) else {
                return;
            };
            (argument_count(args, self.src), false)
        } else if dk == ks.function_declarator && value.is_none() {
            (
                decl.child_by_field_id(fields().parameters)
                    .and_then(|args| argument_count(args, self.src)),
                false,
            )
        } else if dk == ks.identifier && value.is_none() {
            (Some(0), true)
        } else {
            return;
        };
        self.construct(type_node, arg_count, decl.span(), ctx, soft);
    }

    /// Pushes a construction of the class named by `type_node` as a bare call of its name
    /// (`Writer`), or of its dotted qualified name (`log.Writer`).
    /// Builtin, `std::`, dependent (template parameter) and elaborated (`struct stat`) types
    /// are skipped.
    fn construct(
        &mut self,
        type_node: AstNode<'_>,
        arg_count: Option<u32>,
        span: Span,
        ctx: &BodyCtx<'_>,
        soft: bool,
    ) {
        let ks = kinds();
        let tk = type_node.kind_id();
        if tk != ks.type_identifier && tk != ks.qualified_identifier && tk != ks.template_type {
            return;
        }
        let raw = compact(self.text(type_node));
        let (scope, base) = split_scope(&raw);
        if scope
            .first()
            .is_some_and(|root| root.is_empty() || root == "std")
        {
            return;
        }
        let name = strip_template_args(&base);
        if is_placeholder_type(&name) || ctx.tparams.contains(&name) {
            return;
        }
        if !scope.is_empty() {
            // `new log::Writer(file)`, `new Version::LevelFileNumIterator(...)`: the qualified
            // type, one dotted callee, so a bare `Writer` of the enclosing class
            // (`DBImpl::Writer`) is never taken for it.
            let mut segments: Vec<String> =
                scope.iter().map(|seg| strip_template_args(seg)).collect();
            segments.push(name);
            if segments.iter().all(|seg| {
                !seg.is_empty() && seg.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
            }) {
                let mut call = CallSite::new(
                    segments.join("."),
                    None,
                    Vec::new(),
                    Some(ctx.callable),
                    span,
                )
                .with_function_reference(soft);
                if let Some(count) = arg_count {
                    call = call.with_arg_count(count);
                }
                self.hir.calls.push(call);
            }
            return;
        }
        let site = Site {
            span,
            arg_count,
            is_path: false,
            was_qualified: false,
            callbacks: Vec::new(),
            soft,
        };
        self.push_call(name, None, Vec::new(), ctx, site);
    }

    /// Infers the binding source of an `auto x = <value>` initializer.
    fn value_source(&self, value: AstNode<'_>, ctx: &BodyCtx<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let vk = value.kind_id();
        if vk == ks.call_expression {
            let (func_opt, args_node) = two_fields(value, fs.function, fs.arguments);
            let func = func_opt?;
            let fk = func.kind_id();
            if fk == ks.template_function || fk == ks.qualified_identifier {
                let raw = self.text(func);
                let (scope, base) = split_scope(raw);
                let (name, args) = split_template_call(&base);
                if let Some(target) = cast_target(&name, &args) {
                    return Some(BindingSource::ExplicitType { type_name: target });
                }
                if scope.last().map(String::as_str) == Some("std")
                    && matches!(name.as_str(), "move" | "forward")
                    && let Some(args_n) = args_node
                    && args_n.named_child_count() == 1
                    && let Some(arg0) = args_n.named_child(0)
                {
                    return self.value_source(arg0, ctx);
                }
            }
            if fk == ks.field_expression
                && let (Some(recv), Some(field)) = two_fields(func, fs.argument, fs.field)
            {
                let field_name = strip_template_args(self.text(field));
                let arg_count = args_node.and_then(|args| argument_count(args, self.src));
                if matches!(field_name.as_str(), "lock" | "get" | "value") && arg_count == Some(0) {
                    let rendered = self.receiver(recv, ctx);
                    if !rendered.is_empty() {
                        return Some(if rendered.contains(['.', '[']) {
                            BindingSource::FieldAccess { expr: rendered }
                        } else {
                            BindingSource::Alias { target: rendered }
                        });
                    }
                }
                if (matches!(field_name.as_str(), "front" | "back") && arg_count == Some(0))
                    || (field_name == "at" && arg_count == Some(1))
                {
                    let rendered = self.receiver(recv, ctx);
                    if !rendered.is_empty() {
                        return Some(BindingSource::FieldAccess {
                            expr: format!("{rendered}[0]"),
                        });
                    }
                }
            }
            Some(BindingSource::CallReturn {
                expr: self.receiver_call(value, ctx),
                return_index: 0,
            })
        } else if vk == ks.new_expression
            || vk == ks.compound_literal_expression
            || vk == ks.cast_expression
        {
            let ty = value.child_by_field_id(fs.type_)?;
            Some(BindingSource::ExplicitType {
                type_name: clean_type(self.text(ty)),
            })
        } else if vk == ks.conditional_expression {
            let (conseq, alt) = two_fields(value, fs.consequence, fs.alternative);
            if let Some(found) = conseq.and_then(|branch| self.value_source(branch, ctx)) {
                return Some(found);
            }
            self.value_source(alt?, ctx)
        } else if vk == ks.field_expression || vk == ks.subscript_expression {
            Some(BindingSource::FieldAccess {
                expr: self.receiver(value, ctx),
            })
        } else if vk == ks.identifier {
            let name = self.text(value);
            if ctx.owner.is_some() && !ctx.locals.contains(name) && !self.globals.contains(name) {
                Some(BindingSource::FieldAccess {
                    expr: format!("this.{name}"),
                })
            } else {
                Some(BindingSource::Alias {
                    target: escape_local_name(name),
                })
            }
        } else if vk == ks.lambda_expression {
            Some(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            })
        } else if vk == ks.pointer_expression || vk == ks.parenthesized_expression {
            let inner = value.named_child(value.named_child_count().saturating_sub(1))?;
            self.value_source(inner, ctx)
        } else {
            None
        }
    }

    /// Lowers `for (T x : xs)` loop variables.
    fn range_for(&mut self, node: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let fs = fields();
        let (Some(type_node), Some(decl), right_node) =
            three_fields(node, fs.type_, fs.declarator, fs.right)
        else {
            return;
        };
        let Some(name) = declarator_name(decl, self.src) else {
            return;
        };
        let declared = clean_type(self.text(type_node));
        let source = if is_placeholder_type(&declared) {
            right_node.map(|right| {
                let collection = self.receiver(right, ctx);
                if let Some(col_ty) = ctx.local_types.get(&collection)
                    && let Some(pair) = extract_collection_pair_args(col_ty)
                {
                    let _prev = ctx.pair_types.insert(name.clone(), pair);
                }
                let _prev = ctx.map_iters.insert(name.clone(), collection.clone());
                BindingSource::CollectionElem { collection }
            })
        } else {
            let _prev_ty = ctx.local_types.insert(name.clone(), declared.clone());
            if let Some(pair) = extract_pair_args(&declared) {
                let _prev_pair = ctx.pair_types.insert(name.clone(), pair);
            }
            Some(BindingSource::ExplicitType {
                type_name: declared,
            })
        };
        if let Some(src) = source {
            self.hir.bindings.push(Binding::new(
                name.clone(),
                src,
                Some(ctx.callable),
                node.span(),
                decl.span(),
            ));
        }
        let _: bool = ctx.locals.insert(name);
    }

    /// Returns `true` if `seg` is a known namespace (declared in this file or a common
    /// nested implementation namespace) and not a type or isolated scope declared in this file.
    fn is_known_namespace(&self, seg: &str) -> bool {
        (self.namespaces.contains(seg) || DETAIL_NAMESPACES.contains(&seg))
            && !self.isolated_ns_types.contains(seg)
            && !self.type_names.contains(seg)
    }

    /// Returns the collection receiver expression when `value` is a map-iterator lookup
    /// (`m_options.find(key)` or `m_options->find(key)`).
    fn find_call_collection(&self, value: AstNode<'_>, ctx: &BodyCtx<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if value.kind_id() != ks.call_expression {
            return None;
        }
        let func = value.child_by_field_id(fs.function)?;
        if func.kind_id() != ks.field_expression {
            return None;
        }
        let (recv_node, field_node) = two_fields(func, fs.argument, fs.field);
        let field = field_node?;
        if strip_template_args(self.text(field)) != "find" {
            return None;
        }
        let recv = recv_node?;
        let rendered = self.receiver(recv, ctx);
        (!rendered.is_empty()).then_some(rendered)
    }

    /// Picks the receiver for a qualified call `a::b::f()`.
    ///
    /// `std::...` keeps its full path (stdlib); isolated namespaces (`numfmt::detail::write`)
    /// keep their isolated scope; `detail::` / `details::` are kept when called from inside a
    /// class (preventing `detail::allocate` from binding to `this->allocate`) or outside that
    /// namespace (preventing `detail::vformat_to` from binding to outer `vformat_to`).
    fn qualified_call_receiver(&self, scope: &[String], ctx: &BodyCtx<'_>) -> Option<String> {
        let first = scope.first()?;
        if first == "std" {
            return Some(scope.join("::"));
        }
        let non_ns: Vec<&String> = scope
            .iter()
            .skip_while(|seg| self.is_known_namespace(seg))
            .collect();
        if let Some(&last) = non_ns.last() {
            if !self.is_known_namespace(last) {
                if non_ns.len() >= 2 && !self.type_names.contains(last) {
                    return Some(
                        non_ns
                            .iter()
                            .map(|seg| seg.as_str())
                            .collect::<Vec<_>>()
                            .join("::"),
                    );
                }
                return Some(last.clone());
            }
            if let Some(&isolated) = non_ns.iter().rev().find(|seg| {
                self.isolated_ns_types.contains(seg.as_str()) || !self.is_known_namespace(seg)
            }) {
                return Some(isolated.clone());
            }
        }
        if let Some(last) = scope.last()
            && matches!(last.as_str(), "detail" | "details")
        {
            if let Some(isolated) = self.isolated_ns() {
                return Some(isolated.to_owned());
            }
            if ctx.owner.is_some() || !self.ns_stack.iter().any(|ns_seg| ns_seg == last) {
                return Some(last.clone());
            }
        }
        None
    }

    /// Walks arguments of a POSIX-syscall wrapper macro such as `FMT_POSIX_CALL(dup(fd))`:
    /// if an argument is a bare builtin call (`dup(fd)`, `open(path.c_str(), ...)`), skips
    /// emitting the outer syscall (which expands to `::dup` and must not bind to `this->dup`)
    /// while still walking its inner argument expressions.
    fn walk_posix_wrapper_args(&mut self, args: AstNode<'_>, ctx: &mut BodyCtx<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(args, |arg| {
            if arg.kind_id() == ks.call_expression {
                let (func_opt, args_opt) = two_fields(arg, fs.function, fs.arguments);
                if let Some(inner_func) = func_opt
                    && inner_func.kind_id() == ks.identifier
                    && crate::is_builtin_function(self.text(inner_func))
                {
                    if let Some(inner_args) = args_opt {
                        self.walk(inner_args, ctx);
                    }
                    return;
                }
            }
            self.walk(arg, ctx);
        });
    }

    /// Rewrites an injected-class-name cast target (`static_cast<iterator_buffer&>(buf)`)
    /// inside a class template specialization to the specialization's own owner name, and
    /// converts nested `Outer::Inner` cast targets into the core's dotted `Outer.Inner` form.
    fn resolve_cast_target(&self, target: String, owner: Option<&str>) -> String {
        if let Some(own) = owner
            && is_specialization_owner(own)
            && own.split('$').next() == Some(target.as_str())
        {
            return own.to_owned();
        }
        if target.contains("::") {
            let (scope, base) = split_scope(&target);
            let mut parts: Vec<String> = scope
                .iter()
                .map(|seg| strip_template_args(seg))
                .skip_while(|seg| self.is_known_namespace(seg))
                .collect();
            if !parts.is_empty() {
                parts.push(base);
                return parts.join(".");
            }
            return base;
        }
        target
    }
}

/// Location and shape of one call site.
struct Site {
    /// Span of the call expression.
    span: Span,
    /// Number of arguments, when no pack expansion makes it unknown.
    arg_count: Option<u32>,
    /// Whether the qualifier is a `::` path.
    is_path: bool,
    /// Whether the original call expression was `::`-qualified (cannot refer to a local).
    was_qualified: bool,
    /// Bare identifier arguments that may name workspace callback functions.
    callbacks: Vec<String>,
    /// Whether this site is a soft reference (silently dropped if unresolved).
    soft: bool,
}

/// Counts the arguments of an `argument_list` / `initializer_list`; `None` when a pack
/// expansion (`args...`) or a macro-looking argument makes the count unknowable.
fn argument_count(args: AstNode<'_>, src: &str) -> Option<u32> {
    let ks = kinds();
    let mut count: u32 = 0;
    let mut cursor = args.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() {
                let kind = child.kind_id();
                if kind == ks.comment {
                    // Ignore comments.
                } else if kind == ks.parameter_pack_expansion
                    || (kind == ks.identifier && AstNode::new(child).text(src) == "__VA_ARGS__")
                {
                    return None;
                } else {
                    count = count.saturating_add(1);
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    Some(count)
}

/// Returns `true` if `node` has a direct `storage_class_specifier` child spelled `keyword`.
fn has_storage_class(node: AstNode<'_>, src: &str, keyword: &str) -> bool {
    let storage_kind = kinds().storage_class_specifier;
    any_named_child(node, |child| {
        child.kind_id() == storage_kind && child.text(src) == keyword
    })
}

/// Whether a member declaration is virtual (`virtual`, or an `override` / `final`
/// specifier on its declarator) and, if so, whether it is `final`.
fn virtual_marker(node: AstNode<'_>, declarator: AstNode<'_>, src: &str) -> Option<bool> {
    let virt_kind = kinds().virtual_specifier;
    let func = find_function_declarator(declarator).unwrap_or(declarator);
    let mut has_specifier = false;
    let mut is_final = false;
    for_each_named_child(func, |child| {
        if child.kind_id() == virt_kind {
            has_specifier = true;
            if child.text(src).trim() == "final" {
                is_final = true;
            }
        }
    });
    // `virtual` is an anonymous token among the declaration specifiers, ahead of the type.
    let head_end = node
        .child_by_field_id(fields().type_)
        .map_or_else(|| declarator.start_byte(), AstNode::start_byte);
    let has_virtual = src.get(node.start_byte()..head_end).is_some_and(|head| {
        head.split(|ch: char| !ch.is_alphanumeric() && ch != '_')
            .any(|word| word == "virtual")
    });
    (has_virtual || has_specifier).then_some(is_final)
}

/// Returns `true` if `node` has a direct named child of `kind_id`.
fn has_child_kind(node: AstNode<'_>, kind_id: u16) -> bool {
    any_named_child(node, |child| child.kind_id() == kind_id)
}

/// Extracts `(A, B)` from `pair<A, B>` / `std::pair<A, B>`.
fn extract_pair_args(ty: &str) -> Option<(String, String)> {
    let (_scope, base) = split_scope(ty);
    if strip_template_args(&base) != "pair" {
        return None;
    }
    let open = base.find('<')?;
    let inner = base
        .get(open.saturating_add(1)..)
        .and_then(|rest| rest.strip_suffix('>'))?;
    let args = split_top_level(inner);
    let (first, second) = (args.first()?, args.get(1)?);
    Some((clean_type(first), clean_type(second)))
}

/// Extracts `(A, B)` when iterating over `map<A, B>`, `unordered_map<A, B>`, or
/// `vector<pair<A, B>>` (any standard container whose element is `pair<A, B>`).
fn extract_collection_pair_args(col_ty: &str) -> Option<(String, String)> {
    let (_scope, base) = split_scope(col_ty);
    let base_name = strip_template_args(&base);
    let open = base.find('<')?;
    let inner = base
        .get(open.saturating_add(1)..)
        .and_then(|rest| rest.strip_suffix('>'))?;
    let args = split_top_level(inner);
    if matches!(
        base_name.as_str(),
        "map" | "multimap" | "unordered_map" | "unordered_multimap"
    ) {
        let (key, val) = (args.first()?, args.get(1)?);
        return Some((clean_type(key), clean_type(val)));
    }
    if let Some(elem) = std_container_elem_type(col_ty) {
        return extract_pair_args(&elem);
    }
    None
}

/// Returns `true` if `decl` is a multi-level pointer declarator (`T** x`), whose indexed
/// elements (`x[i]`) have type `T*` (cleaned to `T`).
fn is_double_pointer(decl: AstNode<'_>) -> bool {
    let pk = kinds().pointer_declarator;
    let decl_field = fields().declarator;
    decl.kind_id() == pk
        && decl
            .child_by_field_id(decl_field)
            .is_some_and(|inner| inner.kind_id() == pk)
}

/// Escapes C/C++ local or parameter identifiers that collide with cross-language receiver
/// keywords (`self`, `Self`, `super`) in the core resolver (where only `this` is a C++ keyword).
fn escape_local_name(name: &str) -> String {
    match name {
        "self" | "Self" | "super" => format!("${name}"),
        _ => name.to_owned(),
    }
}

/// Returns `true` if the first non-comment top-level item of the translation unit is a
/// conditional compilation guard (`#ifndef MACRO` or `#if !defined(MACRO)`) whose body
/// immediately raises `#error` — indicating an alternate-target file that does not compile in
/// the default build.
fn has_leading_ifndef_error_guard(root: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let mut first_opt = None;
    let mut cursor = root.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && child.kind_id() != ks.comment {
                first_opt = Some(AstNode::new(child));
                break;
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    let Some(first) = first_opt else {
        return false;
    };
    let fk = first.kind_id();
    if fk != ks.preproc_ifdef && fk != ks.preproc_if {
        return false;
    }
    let mut lines = first
        .text(src)
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with("//") && !line.starts_with("/*"));
    let Some(cond_line) = lines.next() else {
        return false;
    };
    let is_negated_guard = cond_line.starts_with("#ifndef")
        || cond_line.starts_with("# ifndef")
        || ((cond_line.starts_with("#if") || cond_line.starts_with("# if"))
            && cond_line.contains("!defined"));
    if !is_negated_guard {
        return false;
    }
    lines.next().is_some_and(|next_line| {
        next_line
            .strip_prefix('#')
            .is_some_and(|rest| rest.trim_start().starts_with("error"))
    })
}

/// Whether the translation unit is a header: `#pragma once`, or wrapped in an include guard
/// (`#ifndef X` immediately followed by `#define X`).
fn is_header_source(root: AstNode<'_>, src: &str) -> bool {
    if src.contains("#pragma")
        && src
            .lines()
            .any(|line| line.trim_start().starts_with("#pragma") && line.contains("once"))
    {
        return true;
    }
    let ks = kinds();
    let fs = fields();
    let mut first_opt = None;
    let mut cursor = root.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && child.kind_id() != ks.comment {
                first_opt = Some(AstNode::new(child));
                break;
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    let Some(first) = first_opt else {
        return false;
    };
    if first.kind_id() != ks.preproc_ifdef || !first.text(src).starts_with("#ifndef") {
        return false;
    }
    let guard = first.child_by_field_id(fs.name).map(|name| name.text(src));
    let mut inner_cursor = first.walk();
    if inner_cursor.goto_first_child() {
        loop {
            let child = inner_cursor.node();
            if child.is_named() {
                let ck = child.kind_id();
                if ck != ks.comment && ck != ks.identifier {
                    return ck == ks.preproc_def
                        && AstNode::new(child)
                            .child_by_field_id(fs.name)
                            .map(|name| name.text(src))
                            == guard;
                }
            }
            if !inner_cursor.goto_next_sibling() {
                break;
            }
        }
    }
    false
}

/// Records `target` as an anonymous embedded deref base on `owner` when it names a concrete
/// or generic target type distinct from `owner` itself and not already present.
fn push_deref_field(target: &str, owner: &str, span: Span, out_fields: &mut Vec<Field>) {
    if target.is_empty()
        || target == "void"
        || target == owner
        || is_placeholder_type(target)
        || out_fields
            .iter()
            .any(|field| field.name.is_none() && field.type_name == target)
    {
        return;
    }
    out_fields.push(Field::new(None, target.to_owned(), span));
}

/// Returns the element/value type argument of a standard C++ container base class
/// (`std::vector<T, ...>` -> `T`, `std::unordered_map<K, V, ...>` -> `V`).
fn std_container_elem_type(base_ty: &str) -> Option<String> {
    let (_scope, base) = split_scope(base_ty);
    let base_name = strip_template_args(&base);
    let arg_idx = match base_name.as_str() {
        "vector" | "deque" | "list" | "forward_list" | "set" | "unordered_set" | "multiset"
        | "unordered_multiset" | "array" | "span" => 0_usize,
        "map" | "unordered_map" | "multimap" | "unordered_multimap" => 1_usize,
        _ => return None,
    };
    let open = base.find('<')?;
    let inner = base
        .get(open.saturating_add(1)..)
        .and_then(|rest| rest.strip_suffix('>'))?;
    let args = split_top_level(inner);
    args.get(arg_idx)
        .map(|arg| clean_type(arg))
        .filter(|arg| !arg.is_empty() && !is_placeholder_type(arg))
}

/// Records `target` as the synthetic `#elem` field on `owner` (from `operator[]` or a
/// standard container base class), enabling element-type resolution for subscript and
/// range-for expressions on custom containers.
fn push_elem_field(target: &str, owner: &str, span: Span, out_fields: &mut Vec<Field>) {
    if target.is_empty()
        || target == "void"
        || target == owner
        || is_placeholder_type(target)
        || target.ends_with("::reference")
        || target.ends_with("::const_reference")
        || target.ends_with("::value_type")
        || out_fields
            .iter()
            .any(|field| field.name.as_deref() == Some("#elem"))
    {
        return;
    }
    out_fields.push(Field::new(
        Some("#elem".to_owned()),
        target.to_owned(),
        span,
    ));
}

/// Renders placeholder call arguments for a receiver-chain call expression so overload
/// resolution in core can match by argument count (`0` -> `"()"`, `2` -> `"(_,_)"`).
fn render_call_args(arg_count: Option<u32>) -> String {
    let Some(count) = arg_count.filter(|&n| n > 0) else {
        return "()".to_owned();
    };
    let capped = usize::try_from(count.min(16)).unwrap_or(16);
    let mut out = String::with_capacity(capped.saturating_mul(2).saturating_add(1));
    out.push('(');
    for idx in 0..capped {
        if idx > 0 {
            out.push(',');
        }
        out.push('_');
    }
    out.push(')');
    out
}

/// Returns the type a cast / smart-pointer factory produces (`make_shared<T>` -> `T`).
fn cast_target(name: &str, args: &[String]) -> Option<String> {
    let is_factory = matches!(
        name,
        "make_shared"
            | "make_unique"
            | "allocate_shared"
            | "static_cast"
            | "dynamic_cast"
            | "reinterpret_cast"
            | "const_cast"
            | "static_pointer_cast"
            | "dynamic_pointer_cast"
            | "any_cast"
    );
    if !is_factory {
        return None;
    }
    args.first().filter(|arg| !arg.is_empty()).cloned()
}

/// Returns `true` if `name` is a POSIX/system-call wrapper macro (`FMT_POSIX_CALL`,
/// `FMT_SYSTEM`) whose argument call expands with leading `::`.
fn is_posix_wrapper_macro(name: &str) -> bool {
    name.ends_with("_POSIX_CALL") || name == "FMT_SYSTEM"
}

/// Returns `true` if a macro replacement body contains an identifier followed by `(`,
/// excluding C/C++ control/operator keywords and compiler attribute intrinsics.
fn macro_body_has_call(body: &str) -> bool {
    let bytes = body.as_bytes();
    let mut idx = 0_usize;
    while idx < bytes.len() {
        let byte = bytes.get(idx).copied().unwrap_or(0);
        if byte == b'"' || byte == b'\'' {
            idx = idx.saturating_add(1);
            while idx < bytes.len() {
                let inner = bytes.get(idx).copied().unwrap_or(0);
                if inner == b'\\' {
                    idx = idx.saturating_add(2);
                    continue;
                }
                idx = idx.saturating_add(1);
                if inner == byte {
                    break;
                }
            }
            continue;
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            let start = idx;
            while idx < bytes.len()
                && bytes
                    .get(idx)
                    .copied()
                    .is_some_and(|ch_byte| ch_byte.is_ascii_alphanumeric() || ch_byte == b'_')
            {
                idx = idx.saturating_add(1);
            }
            let ident = body.get(start..idx).unwrap_or_default();
            let mut look = idx;
            while look < bytes.len()
                && bytes
                    .get(look)
                    .copied()
                    .is_some_and(|ws| matches!(ws, b' ' | b'\t'))
            {
                look = look.saturating_add(1);
            }
            if bytes.get(look) == Some(&b'(')
                && !matches!(
                    ident,
                    "if" | "while"
                        | "for"
                        | "switch"
                        | "return"
                        | "sizeof"
                        | "typeof"
                        | "alignof"
                        | "decltype"
                        | "noexcept"
                        | "defined"
                        | "__attribute__"
                        | "__declspec"
                )
            {
                return true;
            }
            continue;
        }
        idx = idx.saturating_add(1);
    }
    false
}

/// Splits `name<args>` into the bare name and its cleaned template arguments.
fn split_template_call(raw: &str) -> (String, Vec<String>) {
    let Some((name, rest)) = raw.split_once('<') else {
        return (raw.trim().to_owned(), Vec::new());
    };
    let inner = rest.strip_suffix('>').unwrap_or(rest);
    let args = split_top_level(inner)
        .into_iter()
        .map(|arg| clean_type(&arg))
        .filter(|arg| !arg.is_empty())
        .collect();
    (name.trim().to_owned(), args)
}

/// Removes all whitespace and comments from an expression string.
fn compact(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while let Some(ch) = rest.chars().next() {
        if let Some(after) = rest.strip_prefix("//") {
            rest = after
                .find('\n')
                .map_or("", |end| after.get(end..).unwrap_or(""));
        } else if let Some(after) = rest.strip_prefix("/*") {
            rest = after
                .find("*/")
                .map_or("", |end| after.get(end.saturating_add(2)..).unwrap_or(""));
        } else {
            if !ch.is_whitespace() {
                out.push(ch);
            }
            rest = rest.get(ch.len_utf8()..).unwrap_or("");
        }
    }
    out
}

/// Returns `true` for deduced or non-informative types (`auto`, `void`, primitives).
fn is_placeholder_type(ty: &str) -> bool {
    matches!(
        ty,
        "" | "auto"
            | "void"
            | "decltype(auto)"
            | "bool"
            | "char"
            | "int"
            | "long"
            | "short"
            | "float"
            | "double"
            | "unsigned"
            | "signed"
            | "size_t"
    )
}

/// Pushes DAG-only `{name}#ref{i}` fields for the type references nested in a field, base or
/// alias type. The `#` never matches a member name, so member lookup ignores them.
fn push_refs(name: &str, refs: Vec<String>, span: Span, out: &mut Vec<Field>) {
    for (ref_idx, reference) in refs.into_iter().enumerate() {
        out.push(Field::new(
            Some(format!("{name}#ref{ref_idx}")),
            reference,
            span,
        ));
    }
}

/// Collects the workspace-resolvable types named inside the template argument lists of the
/// type `node` (`std::vector<std::shared_ptr<sink>>` -> `sink`, `conditional_t<B, context,
/// generic_context<basic_appender<Char>, Char>>` -> `context`, `generic_context`,
/// `basic_appender`), including parameter types of function-type arguments
/// (`std::function<void(const filename_t &)>`).
///
/// Skipped: template parameters (and types qualified by one), primitives, `std::` names (the
/// standard library is external) and `main`, the type already recorded for the declaration.
fn type_arg_refs(node: AstNode<'_>, src: &str, tparams: &[String], main: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut cursor = node.walk();
    collect_type_arg_refs_cursor(&mut cursor, src, false, &mut out);
    let mut seen: FxHashSet<String> = FxHashSet::default();
    out.retain(|reference| {
        let (scope, base) = split_scope(reference);
        let head = scope.first().map_or_else(
            || strip_template_args(&base),
            |seg| strip_template_args(seg),
        );
        !head.is_empty()
            && head != "std"
            && !tparams.contains(&head)
            && reference != main
            && seen.insert(reference.clone())
    });
    out
}

/// Recursive worker of [`type_arg_refs`]; `in_args` is set below a `template_argument_list`.
fn collect_type_arg_refs_cursor(
    cursor: &mut TreeCursor<'_>,
    src: &str,
    in_args: bool,
    out: &mut Vec<String>,
) {
    let ks = kinds();
    let node = AstNode::new(cursor.node());
    let nk = node.kind_id();
    let below_args = in_args || nk == ks.template_argument_list;
    if below_args
        && (nk == ks.type_descriptor || nk == ks.parameter_declaration)
        && let Some(ty) = node.child_by_field_id(fields().type_)
    {
        let tk = ty.kind_id();
        if tk == ks.type_identifier
            || tk == ks.qualified_identifier
            || tk == ks.template_type
            || tk == ks.dependent_type
        {
            let cleaned = clean_type(ty.text(src));
            if !cleaned.is_empty() {
                out.push(cleaned);
            }
        }
    }
    for_each_named_child_cursor(cursor, |child_cursor| {
        let ck = child_cursor.node().kind_id();
        if ck != ks.field_declaration_list
            && ck != ks.enumerator_list
            && ck != ks.compound_statement
        {
            collect_type_arg_refs_cursor(child_cursor, src, below_args, out);
        }
    });
}

/// Returns the base name of a record name (`formatter<T>` / `fmt::formatter<T>` -> `formatter`).
fn record_base_name(raw: &str) -> String {
    let (_scope, base) = split_scope(raw);
    strip_template_args(&base)
}

/// Encodes one template specialization argument into a compact token free of characters
/// (`<`, `>`, `[`, `]`, `.`, `:`) that core type lookup strips or splits.
fn specialization_arg_token(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in compact(raw).chars() {
        match ch {
            '*' => out.push_str("_ptr"),
            '&' => out.push_str("_ref"),
            other if other.is_alphanumeric() || other == '_' => out.push(other),
            _ => out.push('_'),
        }
    }
    out.trim_matches('_').to_owned()
}

/// Returns `true` if `arg` is an SFINAE guard template argument (`enable_if_t<...>`,
/// `std::enable_if<...>`, `void_t<...>`).
fn is_sfinae_arg(arg: &str) -> bool {
    let (_scope, base) = split_scope(arg);
    matches!(
        strip_template_args(&base).as_str(),
        "enable_if_t" | "enable_if" | "void_t"
    )
}

/// Propagates calls from single-definition same-file function-like macros (`FLUSH_BLOCK` ->
/// `FLUSH_BLOCK_ONLY` -> `_tr_flush_block`, `flush_pending`) directly to their same-file
/// callers at the macro invocation's span.
fn inline_same_file_macro_calls(hir: &mut hir::File, macro_counts: &FxHashMap<String, usize>) {
    let macro_indices: FxHashMap<String, usize> = hir
        .callables
        .iter()
        .enumerate()
        .filter(|(_idx, callable)| {
            callable.owner_type.is_none() && macro_counts.get(&callable.name) == Some(&1)
        })
        .map(|(idx, callable)| (callable.name.clone(), idx))
        .collect();
    if macro_indices.is_empty() {
        return;
    }
    let mut calls_by_macro: FxHashMap<usize, Vec<CallSite>> = FxHashMap::default();
    for call in &hir.calls {
        if let Some(enclosing) = call.enclosing_callable
            && macro_indices
                .values()
                .any(|&macro_idx| macro_idx == enclosing)
        {
            calls_by_macro
                .entry(enclosing)
                .or_default()
                .push(call.clone());
        }
    }
    let mut added: Vec<CallSite> = Vec::new();
    for call in &hir.calls {
        let Some(caller_idx) = call.enclosing_callable else {
            continue;
        };
        if call.qualifier.is_some() {
            continue;
        }
        let Some(&first_macro) = macro_indices.get(&call.callee) else {
            continue;
        };
        if caller_idx == first_macro {
            continue;
        }
        let mut visited: FxHashSet<usize> = FxHashSet::default();
        let _: bool = visited.insert(caller_idx);
        let mut queue: Vec<(usize, u8)> = vec![(first_macro, 0)];
        while let Some((macro_idx, depth)) = queue.pop() {
            if depth > 2 || !visited.insert(macro_idx) {
                continue;
            }
            let Some(inner_calls) = calls_by_macro.get(&macro_idx) else {
                continue;
            };
            for inner in inner_calls {
                if inner.qualifier.is_none()
                    && let Some(&nested_macro) = macro_indices.get(&inner.callee)
                {
                    queue.push((nested_macro, depth.saturating_add(1)));
                } else {
                    let mut propagated = inner.clone();
                    propagated.enclosing_callable = Some(caller_idx);
                    propagated.span = call.span;
                    added.push(propagated);
                }
            }
        }
    }
    hir.calls.extend(added);
}

/// Returns the type name for a record or out-of-line scope segment.
///
/// The primary template (`foo<T>` with template params `[T]`) maps to `foo`, and so do
/// SFINAE partial specializations (`file_print_buffer<F, enable_if_t<...>>`); explicit and
/// concrete partial specializations get a `$`-separated discriminator
/// (`iterator_buffer$T_ptr,T,fixed_buffer_traits`) free of `<...>` so core type lookup never
/// collapses them onto the primary template.
fn record_name(raw: &str, tparams: &[String]) -> String {
    let (_scope, last) = split_scope(raw);
    let bare = strip_template_args(&last);
    let Some(open) = last.find('<') else {
        return bare;
    };
    let inner = last
        .get(open.saturating_add(1)..)
        .map_or("", |rest| rest.strip_suffix('>').unwrap_or(rest));
    let raw_args = split_top_level(inner);
    let trimmed_args: Vec<String> = raw_args.iter().map(|arg| compact(arg)).collect();
    if trimmed_args.as_slice() == tparams {
        return bare;
    }
    let non_sfinae: Vec<&str> = trimmed_args
        .iter()
        .map(String::as_str)
        .filter(|arg| !is_sfinae_arg(arg))
        .collect();
    if non_sfinae.len() == tparams.len()
        && non_sfinae
            .iter()
            .zip(tparams)
            .all(|(arg, param)| *arg == param.as_str())
    {
        return bare;
    }
    let rendered: Vec<String> = raw_args
        .iter()
        .map(|arg| specialization_arg_token(arg))
        .collect();
    format!("{bare}${}", rendered.join(","))
}

/// Parses a `template <...>` parameter list into the declared parameter names.
fn template_params(node: AstNode<'_>, src: &str) -> Vec<String> {
    let fs = fields();
    let Some(list) = node.child_by_field_id(fs.parameters) else {
        return Vec::new();
    };
    let ks = kinds();
    let mut out = Vec::new();
    for_each_named_child(list, |param| {
        let pk = param.kind_id();
        let name = if pk == ks.type_parameter_declaration
            || pk == ks.variadic_type_parameter_declaration
        {
            param
                .named_child(param.named_child_count().saturating_sub(1))
                .map(|ident| ident.text(src).to_owned())
        } else if pk == ks.optional_type_parameter_declaration {
            param
                .child_by_field_id(fs.name)
                .map(|ident| ident.text(src).to_owned())
        } else if pk == ks.parameter_declaration || pk == ks.optional_parameter_declaration {
            param
                .child_by_field_id(fs.declarator)
                .and_then(|decl| declarator_name(decl, src))
        } else {
            None
        };
        if let Some(found) = name.filter(|found| !found.is_empty()) {
            out.push(found);
        }
    });
    out
}

/// Unwraps pointer/reference/attributed declarators down to a `function_declarator` or
/// conversion operator (`operator_cast`).
fn find_function_declarator(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let decl_field = fields().declarator;
    let mut current = node;
    for _ in 0..8_u8 {
        let ck = current.kind_id();
        if ck == ks.function_declarator || ck == ks.operator_cast {
            return Some(current);
        }
        current = current
            .child_by_field_id(decl_field)
            .or_else(|| current.named_child(current.named_child_count().saturating_sub(1)))?;
    }
    None
}

/// Returns the `parameter_list` node of a `function_declarator` or `operator_cast`.
fn parameter_list(func_decl: AstNode<'_>) -> Option<AstNode<'_>> {
    let fs = fields();
    if let Some(list) = func_decl.child_by_field_id(fs.parameters) {
        return Some(list);
    }
    if func_decl.kind_id() == kinds().operator_cast {
        let mut current = func_decl.child_by_field_id(fs.abstract_declarator)?;
        for _ in 0..8_u8 {
            if let Some(list) = current.child_by_field_id(fs.parameters) {
                return Some(list);
            }
            current = current.child_by_field_id(fs.declarator)?;
        }
    }
    None
}

/// Returns `true` if `node` is (or wraps) a `function_declarator` or `operator_cast`.
fn contains_function_declarator(node: AstNode<'_>) -> bool {
    find_function_declarator(node).is_some()
}

/// Finds the bare callee name of the outermost `call_expression` inside a `decltype(...)`
/// type node (`decltype(get_file(static_cast<FILE*>(nullptr), 0))` -> `Some("get_file")`).
fn find_decltype_callee(node: AstNode<'_>, src: &str) -> Option<String> {
    let mut cursor = node.walk();
    find_decltype_callee_cursor(&mut cursor, src)
}

/// Cursor worker for [`find_decltype_callee`].
fn find_decltype_callee_cursor(cursor: &mut TreeCursor<'_>, src: &str) -> Option<String> {
    let node = AstNode::new(cursor.node());
    if node.kind_id() == kinds().call_expression {
        let func = node.child_by_field_id(fields().function)?;
        let (_scope, base) = split_scope(func.text(src));
        let callee = strip_template_args(&base);
        return (!callee.is_empty()).then_some(callee);
    }
    if cursor.goto_first_child() {
        let mut found = None;
        loop {
            if cursor.node().is_named() {
                found = find_decltype_callee_cursor(cursor, src);
                if found.is_some() {
                    break;
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
        let _: bool = cursor.goto_parent();
        return found;
    }
    None
}

/// Returns the innermost declared identifier of a declarator.
fn declarator_name(node: AstNode<'_>, src: &str) -> Option<String> {
    let ks = kinds();
    let decl_field = fields().declarator;
    let mut current = node;
    for _ in 0..8_u8 {
        let ck = current.kind_id();
        if ck == ks.identifier || ck == ks.field_identifier || ck == ks.type_identifier {
            return Some(current.text(src).to_owned());
        } else if ck == ks.init_declarator
            || ck == ks.pointer_declarator
            || ck == ks.reference_declarator
            || ck == ks.array_declarator
            || ck == ks.attributed_declarator
            || ck == ks.parenthesized_declarator
            || ck == ks.function_declarator
        {
            current = current
                .child_by_field_id(decl_field)
                .or_else(|| current.named_child(current.named_child_count().saturating_sub(1)))?;
        } else {
            return None;
        }
    }
    None
}

#[cfg(test)]
mod compact_tests {
    use super::compact;

    #[test]
    fn compact_drops_whitespace_and_comments() {
        assert_eq!(compact("a < b, // note\n c /* x */ >"), "a<b,c>");
    }
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{BindingSource, CallableKind, TypeKind, Visibility};

    use super::file;

    #[test]
    fn records_the_namespace_of_each_type() {
        // One package per file, but each type keeps its own namespace so a reference
        // qualified by any of its segments (`level::level_enum`) can bind it.
        let source = concat!(
            "namespace sample {\n",
            "struct top {};\n",
            "namespace level {\n",
            "enum level_enum { off };\n",
            "}\n",
            "namespace details {\n",
            "void a() {}\n",
            "void b() {}\n",
            "}\n",
            "}\n",
            "struct global {};\n",
        );

        let hir = file(source).expect("valid C++ should extract");

        assert_eq!(hir.package.as_deref(), Some("details"));
        let scopes: Vec<(&str, Option<&str>)> = hir
            .types
            .iter()
            .map(|decl| (decl.name.as_str(), decl.namespace.as_deref()))
            .collect();
        assert_eq!(
            scopes,
            vec![
                ("top", Some("sample")),
                ("level_enum", Some("sample::level")),
                ("global", None),
            ]
        );
    }

    #[test]
    fn extracts_cpp_includes_classes_methods_bindings_and_calls() {
        let source = concat!(
            "#include <vector>\n",
            "#include \"store.h\"\n",
            "namespace app {\n",
            "class Server {\n",
            "    Store* store;\n",
            "    void run() {\n",
            "        auto client = make_client();\n",
            "        client.send();\n",
            "        store->flush();\n",
            "    }\n",
            "};\n",
            "void helper() {}\n",
            "}\n",
        );

        let hir = file(source).expect("valid C++ should extract");

        assert_eq!(hir.package.as_deref(), Some("app"));
        assert_eq!(hir.imports.len(), 3);
        assert_eq!(hir.imports[0].path, "vector");
        assert_eq!(hir.imports[1].path, "store.h");
        assert_eq!(hir.imports[2].path, "store.h#impl");

        assert_eq!(hir.types.len(), 1);
        assert_eq!(hir.types[0].kind, TypeKind::Class);
        assert_eq!(hir.types[0].fields[0].type_name, "Store");
        assert_eq!(hir.callables[0].kind, CallableKind::Method);
        assert_eq!(hir.callables[0].owner_type.as_deref(), Some("Server"));

        assert!(hir.calls.iter().any(|call| call.callee == "make_client"));
        assert!(
            hir.calls.iter().any(|call| {
                call.qualifier.as_deref() == Some("client") && call.callee == "send"
            })
        );
        assert!(hir.calls.iter().any(|call| {
            call.qualifier.as_deref() == Some("this.store") && call.callee == "flush"
        }));
    }

    #[test]
    fn a_parenthesized_function_name_is_the_function() {
        let source = concat!(
            "LUALIB_API lua_State *(luaL_newstate) (void) { return 0; }\n",
            "int (lua_gettop) (lua_State *L);\n",
            "int (plain) (int x) { return x; }\n",
        );

        let hir = file(source).expect("valid C should extract");

        let names: Vec<&str> = hir
            .callables
            .iter()
            .map(|callable| callable.name.as_str())
            .collect();
        assert_eq!(names, ["luaL_newstate", "plain"]);
    }

    #[test]
    fn extracts_arity_linkage_paths_and_constructions() {
        let source = concat!(
            "#define CHECK(x, ...) (x)\n",
            "#define LIB_CHECK(x) (x)\n",
            "struct W {\n",
            "    W(int a, int b = 0) {}\n",
            "    W(const W &) = delete;\n",
            "    static W make();\n",
            "    void log(const char *fmt, ...) {}\n",
            "};\n",
            "W W::make() { return W(1); }\n",
            "void put(int a, int b = 1);\n",
            "void put(int a, int b) {}\n",
            "void ext(int a, int b) {}\n",
            "static void hidden(int a) {}\n",
            "namespace { void anon() {} }\n",
            "void use() {\n",
            "    W w(1, 2);\n",
            "    W *p = new W(3);\n",
            "    W d;\n",
            "    ns::f(1, 2, 3);\n",
            "    W::make();\n",
            "    struct local { int run() { return handle(1); } };\n",
            "    local(1);\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let callable = |name: &str| {
            hir.callables
                .iter()
                .find(|callable| callable.name == name)
                .expect("callable")
        };
        let ctors: Vec<_> = hir
            .callables
            .iter()
            .filter(|ctor| ctor.name == "W")
            .collect();
        assert_eq!(ctors.len(), 1, "= delete is skipped");
        assert_eq!((ctors[0].params.len(), ctors[0].optional_params), (2, 1));
        assert!(callable("log").is_variadic);
        assert!(callable("make").is_static);
        assert_eq!(
            callable("put").optional_params,
            1,
            "default from the prototype"
        );
        assert_eq!(
            callable("ext").optional_params,
            2,
            "prototype may be in a header"
        );
        assert_eq!(callable("hidden").visibility, Visibility::File);
        assert_eq!(callable("anon").visibility, Visibility::File);
        assert_eq!(callable("use").visibility, Visibility::Unknown);
        assert_eq!(callable("CHECK").visibility, Visibility::File);
        assert!(callable("CHECK").is_variadic);
        assert!(
            !hir.callables
                .iter()
                .any(|macro_fn| macro_fn.name == "LIB_CHECK")
        );

        let constructions: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "W" && call.qualifier.is_none())
            .map(|call| (call.arg_count, call.function_reference))
            .collect();
        assert_eq!(
            constructions,
            vec![
                (Some(1), false),
                (Some(2), false),
                (Some(1), false),
                (Some(0), true),
            ]
        );
        let path_call = hir.calls.iter().find(|call| call.callee == "f").expect("f");
        assert_eq!(path_call.qualifier.as_deref(), Some("ns"));
        assert!(path_call.qualifier_is_path);
        assert_eq!(path_call.arg_count, Some(3));
        let use_idx = hir.callables.iter().position(|item| item.name == "use");
        assert!(
            !hir.calls
                .iter()
                .any(|call| call.callee == "handle" && call.enclosing_callable == use_idx),
            "local class methods' calls do not belong to the enclosing function"
        );
        assert!(
            hir.calls
                .iter()
                .any(|call| call.callee == "handle" && call.enclosing_callable != use_idx),
            "local class methods are extracted"
        );
        assert!(
            !hir.calls.iter().any(|call| call.callee == "local"),
            "function-local class name shadows workspace types"
        );
    }

    #[test]
    fn extracts_macro_wrapped_out_of_line_template_methods() {
        let source = concat!(
            "SAMPLE_NAMESPACE_BEGIN\n",
            "namespace details {\n",
            "class SAMPLE_API registry : public base<int> {\n",
            "    std::shared_ptr<logger> default_logger_;\n",
            "};\n",
            "SAMPLE_INLINE registry::registry() : base<int>(1) {}\n",
            "template <typename T> void foo<T>::bar(const T &v) SAMPLE_NOEXCEPT {\n",
            "    auto l = std::make_shared<logger>(v);\n",
            "    l->flush();\n",
            "    os::now();\n",
            "}\n",
            "}\n",
            "SAMPLE_NAMESPACE_END\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let registry = &hir.types[0];
        assert_eq!(registry.name, "registry");
        assert_eq!(registry.fields[0].name, None);
        assert_eq!(registry.fields[0].type_name, "base<int>");
        assert_eq!(registry.fields[1].type_name, "logger");
        assert_eq!(hir.callables[0].kind, CallableKind::Constructor);
        assert_eq!(hir.callables[1].owner_type.as_deref(), Some("foo"));
        assert_eq!(hir.callables[1].type_params, vec!["T".to_owned()]);
        assert!(hir.calls.iter().any(|call| call.callee == "base"));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "l"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "logger".to_owned(),
                    }
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.qualifier.as_deref() == Some("l") && call.callee == "flush" })
        );
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.qualifier.as_deref() == Some("os") && call.callee == "now" })
        );
    }

    #[test]
    fn records_type_references_nested_in_template_arguments() {
        let source = concat!(
            "template <typename Char> using buffered_context =\n",
            "    conditional_t<std::is_same<Char, char>::value, context,\n",
            "                  generic_context<basic_appender<Char>, Char>>;\n",
            "template <typename Mutex>\n",
            "class dist_sink : public base_sink<Mutex>, details::holder<a::B, int> {\n",
            "    std::vector<std::shared_ptr<sink>> sinks_;\n",
            "    std::function<void(const filename_t &)> cb_;\n",
            "    std::map<Mutex, int> by_mutex_;\n",
            "};\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let refs = |idx: usize| -> Vec<(Option<String>, String)> {
            hir.types[idx]
                .fields
                .iter()
                .map(|field| (field.name.clone(), field.type_name.clone()))
                .collect()
        };
        let named = |name: &str, ty: &str| (Some(name.to_owned()), ty.to_owned());
        assert_eq!(hir.types[0].name, "buffered_context");
        assert_eq!(
            refs(0)[1..],
            [
                named("#ref0", "context"),
                named("#ref1", "generic_context<basic_appender<Char>, Char>"),
                named("#ref2", "basic_appender<Char>"),
            ]
        );
        assert_eq!(hir.types[1].name, "dist_sink");
        let fields = refs(1);
        assert!(fields.contains(&named("#ref0", "a::B")));
        assert!(fields.contains(&named("sinks_#ref0", "sink")));
        assert!(fields.contains(&named("cb_#ref0", "filename_t")));
        assert!(
            !fields
                .iter()
                .any(|(name, ty)| name.as_deref() == Some("by_mutex_#ref0") || ty == "Mutex")
        );
    }

    #[test]
    fn merges_preprocessor_alternatives_of_one_declaration() {
        let source = concat!(
            "namespace sample {\n",
            "#ifdef WIDE\n",
            "typedef std::wstring filename_t;\n",
            "#else\n",
            "typedef std::string filename_t;\n",
            "#endif\n",
            "namespace other { using filename_t = int; }\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        assert_eq!(hir.types.len(), 2);
        let targets: Vec<&str> = hir.types[0]
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(targets, ["std::wstring", "std::string"]);
    }

    #[test]
    fn names_nested_records_by_their_enclosing_class() {
        // `SkipList::Iterator` and `SkipList::Node` are not the public `ns::Iterator`;
        // out-of-line members attach to the nested class, a `Node*` in a
        // member of the owner is the nested `Node`, and a pure virtual is a bodyless virtual.
        let source = concat!(
            "namespace ns {\n",
            "class Plain { struct Inner {}; };\n",
            "template <typename K> class Tmpl {\n",
            "  struct Node { explicit Node(K k) {} };\n",
            "  class Iterator { public: void Next(); Node* node_; };\n",
            "  Node* Make() { return new Node(K()); }\n",
            "};\n",
            "template <typename K> void Tmpl<K>::Iterator::Next() { Node* n = node_; }\n",
            "class Base { public: virtual bool Valid() const = 0; };\n",
            "void f() { new log::Writer(1); }\n",
            "}\n",
        );

        let hir = file(source).expect("valid C++ should extract");

        let names: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
        for nested in ["Plain.Inner", "Tmpl.Node", "Tmpl.Iterator"] {
            assert!(names.contains(&nested), "{names:?}");
        }
        let next = hir
            .callables
            .iter()
            .find(|callable| callable.name == "Next" && callable.has_body)
            .expect("out-of-line Next");
        assert_eq!(next.owner_type.as_deref(), Some("Tmpl.Iterator"));
        let ctor = hir
            .callables
            .iter()
            .find(|callable| callable.name == "Node")
            .expect("nested constructor");
        assert_eq!(ctor.kind, CallableKind::Constructor);
        assert_eq!(ctor.owner_type.as_deref(), Some("Tmpl.Node"));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "n"
                && matches!(&binding.source, BindingSource::ExplicitType { type_name }
                    if type_name == "Tmpl::Node<K>")
        }));
        let valid = hir
            .callables
            .iter()
            .find(|callable| callable.name == "Valid")
            .expect("pure virtual");
        assert!(!valid.has_body);
        assert_eq!(valid.is_virtual, Some(true));
        assert_eq!(valid.owner_type.as_deref(), Some("Base"));
        assert!(hir.calls.iter().any(|call| call.callee == "log.Writer"));
        assert!(!hir.calls.iter().any(|call| call.callee == "Writer"));
    }

    #[test]
    fn qualifies_member_and_local_aliases() {
        let source = concat!(
            "struct buffer { int n; };\n",
            "struct writer {\n",
            "  using base = buffer;\n",
            "  base held;\n",
            "  void run() {\n",
            "    using traits = detail::float_traits<double>;\n",
            "    traits::max();\n",
            "    base::reset();\n",
            "    base(held);\n",
            "  }\n",
            "};\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let writer = hir
            .types
            .iter()
            .find(|decl| decl.name == "writer")
            .expect("writer is extracted");
        assert!(
            writer
                .fields
                .iter()
                .any(|field| field.type_name == "writer::base")
        );
        let calls: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(calls.contains(&(Some("float_traits"), "max")), "{calls:?}");
        assert!(calls.contains(&(Some("buffer"), "reset")), "{calls:?}");
        assert!(calls.contains(&(None, "writer.base")), "{calls:?}");
    }

    #[test]
    fn base_initializers_named_like_fields_call_the_base_constructor() {
        let source = concat!(
            "class exception { public: explicit exception(int m) : m_(m) {} int m_; };\n",
            "class parsing : public ns::exception {\n",
            "  public: explicit parsing(int m) : exception(m), count(m) {}\n",
            "  int count;\n",
            "};\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let callees: Vec<_> = hir.calls.iter().map(|call| call.callee.as_str()).collect();
        assert_eq!(callees, ["exception"], "fields are not constructor calls");
    }

    #[test]
    fn function_like_macro_bodies_call_what_they_spell() {
        let source = concat!(
            "#define check_exp(c, e) (lua_assert(c), (e))\n",
            "#define setobj(L, o1, o2) \\\n",
            "    { TValue *io = (o1); copy(io, o2); checkliveness(L, io); }\n",
            "#define open_paren(x) begin(x\n",
            "#define gco2t(o) check_exp((o)->tt == 5, &((cast_u(o))->h))\n",
            "#define apply(f, x) f(x) ## tail\n",
            "int use(void) { return check_exp(1, 2); }\n",
        );
        let hir = file(source).expect("valid C should extract");
        let calls_of = |name: &str| -> Vec<(&str, u32)> {
            let idx = hir
                .callables
                .iter()
                .position(|callable| callable.name == name);
            hir.calls
                .iter()
                .filter(|call| call.enclosing_callable == idx && idx.is_some())
                .map(|call| (call.callee.as_str(), call.span.start_line))
                .collect()
        };
        assert_eq!(calls_of("check_exp"), [("lua_assert", 1)]);
        assert_eq!(
            calls_of("setobj"),
            [("copy", 3), ("checkliveness", 3)],
            "continued lines keep their numbers"
        );
        assert!(
            calls_of("open_paren").is_empty(),
            "unbalanced bodies are skipped"
        );
        assert_eq!(
            calls_of("gco2t"),
            [("check_exp", 5), ("cast_u", 5), ("lua_assert", 5)]
        );
        assert!(calls_of("apply").is_empty(), "parameters are not callees");
        assert_eq!(calls_of("use"), [("check_exp", 7), ("lua_assert", 7)]);
    }

    #[test]
    fn function_templates_carry_their_own_defaults_unless_defined_out_of_line() {
        let source = concat!(
            "template <typename T> T pad(T out, int width) { return out; }\n",
            "template <typename T> T fill(T out, int width = 0) { return out; }\n",
            "template <typename F>\n",
            "SAMPLE_INLINE int make(const char *name, int mode) { return 0; }\n",
            "int plain(int a, int b) { return a; }\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let optional = |name: &str| {
            hir.callables
                .iter()
                .find(|callable| callable.name == name)
                .map(|callable| callable.optional_params)
        };
        assert_eq!(
            optional("pad"),
            Some(0),
            "a template is its own declaration"
        );
        assert_eq!(optional("fill"), Some(1));
        assert_eq!(
            optional("make"),
            Some(2),
            "declared with defaults elsewhere"
        );
        assert_eq!(optional("plain"), Some(2), "prototype may be in a header");
    }

    #[test]
    fn recovers_macro_prefixed_c_definitions_and_inline_conditionals() {
        let source = concat!(
            "local block_state stored(state *s) { return run(s); }\n",
            "void ZLIB_INTERNAL z_error(char *m) { report(m); }\n",
            "int reset(z_streamp strm) {\n",
            "    strm->status =\n",
            "#ifdef GZIP\n",
            "        strm->wrap == 2 ? GZIP_STATE :\n",
            "#endif\n",
            "        INIT_STATE;\n",
            "    return 0;\n",
            "}\n",
            "int after(void) { return reset(0); }\n",
        );
        let hir = file(source).expect("valid C should extract");
        let spans: Vec<(&str, u32)> = hir
            .callables
            .iter()
            .map(|callable| (callable.name.as_str(), callable.span.end_line))
            .collect();
        assert_eq!(
            spans,
            [("stored", 1), ("z_error", 2), ("reset", 10), ("after", 11)]
        );
    }

    #[test]
    fn extracts_thread_safety_annotated_classes_and_fields() {
        let source = concat!(
            "namespace storage {\n",
            "namespace port {\n",
            "class LOCKABLE Mutex {\n",
            " public:\n",
            "  void Lock() EXCLUSIVE_LOCK_FUNCTION() { mu_.lock(); }\n",
            "  void Unlock() UNLOCK_FUNCTION() { mu_.unlock(); }\n",
            "  void AssertHeld() ASSERT_EXCLUSIVE_LOCK() {}\n",
            "};\n",
            "class CondVar { public: void Signal() {} };\n",
            "}\n",
            "class DBImpl {\n",
            "  port::Mutex mutex_;\n",
            "  port::CondVar background_work_finished_signal_ GUARDED_BY(mutex_);\n",
            "  VersionSet* const versions_ GUARDED_BY(mutex_);\n",
            "  Status bg_error_ GUARDED_BY(mutex_);\n",
            "};\n",
            "class SCOPED_LOCKABLE MutexLock {\n",
            " public:\n",
            "  explicit MutexLock(port::Mutex* mu) EXCLUSIVE_LOCK_FUNCTION(mu) : mu_(mu) {\n",
            "    this->mu_->Lock();\n",
            "  }\n",
            "  ~MutexLock() UNLOCK_FUNCTION() { this->mu_->Unlock(); }\n",
            " private:\n",
            "  port::Mutex* const mu_;\n",
            "};\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let mutex = hir
            .types
            .iter()
            .find(|decl| decl.name == "Mutex")
            .expect("LOCKABLE Mutex should be extracted");
        assert_eq!(mutex.namespace.as_deref(), Some("storage::port"));
        let mutex_methods: Vec<&str> = hir
            .callables
            .iter()
            .filter(|callable| callable.owner_type.as_deref() == Some("Mutex"))
            .map(|callable| callable.name.as_str())
            .collect();
        assert_eq!(mutex_methods, ["Lock", "Unlock", "AssertHeld"]);
        let db_impl = hir
            .types
            .iter()
            .find(|decl| decl.name == "DBImpl")
            .expect("DBImpl should be extracted");
        let db_fields: Vec<(Option<&str>, &str)> = db_impl
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .collect();
        assert!(db_fields.contains(&(Some("mutex_"), "port::Mutex")));
        assert!(db_fields.contains(&(Some("background_work_finished_signal_"), "port::CondVar")));
        assert!(db_fields.contains(&(Some("versions_"), "VersionSet")));
        assert!(db_fields.contains(&(Some("bg_error_"), "Status")));
        let lock_calls: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(lock_calls.contains(&(Some("this.mu_"), "Lock")));
        assert!(lock_calls.contains(&(Some("this.mu_"), "Unlock")));
    }

    #[test]
    fn resolves_namespace_qualified_and_global_scope_calls() {
        let source = concat!(
            "namespace fmt {\n",
            "namespace detail {\n",
            "void helper() {}\n",
            "class registry { public: static registry& instance(); void flush() {} };\n",
            "}\n",
            "class file {\n",
            " public:\n",
            "  void dup(int fd) {\n",
            "    int first = ::dup(fd);\n",
            "    int second = FMT_POSIX_CALL(dup(fd));\n",
            "    int third = FMT_POSIX_CALL(open(path.c_str(), 0));\n",
            "    detail::helper();\n",
            "    fmt::detail::helper();\n",
            "    detail::registry::instance().flush();\n",
            "  }\n",
            "};\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        assert!(
            !hir.calls.iter().any(|call| call.callee == "dup"),
            "::dup and FMT_POSIX_CALL(dup) must not emit bare dup calls"
        );
        assert!(
            !hir.calls.iter().any(|call| call.callee == "open"),
            "FMT_POSIX_CALL(open) must not emit bare open calls"
        );
        assert!(
            hir.calls.iter().any(|call| call.callee == "c_str"),
            "arguments inside FMT_POSIX_CALL(open(...)) are still walked"
        );
        let helper_calls: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "helper")
            .collect();
        assert_eq!(helper_calls.len(), 2);
        assert!(
            helper_calls
                .iter()
                .all(|call| call.qualifier.as_deref() == Some("detail") && call.qualifier_is_path)
        );
        assert!(hir.calls.iter().any(|call| {
            call.callee == "instance"
                && call.qualifier.as_deref() == Some("registry")
                && call.qualifier_is_path
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "flush" && call.qualifier.as_deref() == Some("registry::instance()")
        }));
    }

    #[test]
    fn disambiguates_class_template_partial_specializations() {
        let source = concat!(
            "template <typename Out, typename T, typename Traits>\n",
            "class iterator_buffer {\n",
            "  void flush() {}\n",
            "  ~iterator_buffer() { flush(); }\n",
            "};\n",
            "template <typename T>\n",
            "class iterator_buffer<T*, T, fixed_buffer_traits> {\n",
            "  static void grow(buffer<T>& buf) { static_cast<iterator_buffer&>(buf).flush(); }\n",
            "  void flush() {}\n",
            "  explicit iterator_buffer(T* out) {}\n",
            "  ~iterator_buffer() { flush(); }\n",
            "};\n",
            "template <typename T> class box {};\n",
            "template <typename T> class box<T*> {};\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let type_names: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
        assert_eq!(
            type_names,
            [
                "iterator_buffer",
                "iterator_buffer$T_ptr,T,fixed_buffer_traits",
                "box",
                "box$T_ptr",
            ]
        );
        let spec_ctor = hir
            .callables
            .iter()
            .find(|callable| {
                callable.owner_type.as_deref()
                    == Some("iterator_buffer$T_ptr,T,fixed_buffer_traits")
                    && callable.name == "iterator_buffer"
            })
            .expect("specialization constructor");
        assert_eq!(spec_ctor.kind, CallableKind::Constructor);
        assert!(hir.calls.iter().any(|call| {
            call.callee == "flush"
                && call.qualifier.as_deref() == Some("iterator_buffer$T_ptr,T,fixed_buffer_traits")
        }));
    }

    #[test]
    fn emits_calls_to_defined_all_caps_function_macros() {
        let source = concat!(
            "#define FLUSH_BLOCK_ONLY(s, last) { _tr_flush_block(s, last); flush_pending(s); }\n",
            "#define FLUSH_BLOCK(s, last) { FLUSH_BLOCK_ONLY(s, last); }\n",
            "#define TRIVIAL_WRAP(x) (x)\n",
            "int deflate_stored(void *s) {\n",
            "    FLUSH_BLOCK(s, 0);\n",
            "    UNKNOWN_MACRO(s);\n",
            "    return TRIVIAL_WRAP(0);\n",
            "}\n",
        );
        let hir = file(source).expect("valid C should extract");
        let names: Vec<&str> = hir
            .callables
            .iter()
            .map(|callable| callable.name.as_str())
            .collect();
        assert!(names.contains(&"FLUSH_BLOCK_ONLY"), "{names:?}");
        assert!(names.contains(&"FLUSH_BLOCK"), "{names:?}");
        assert!(!names.contains(&"TRIVIAL_WRAP"), "{names:?}");
        assert!(hir.calls.iter().any(|call| call.callee == "FLUSH_BLOCK"));
        assert!(
            hir.calls
                .iter()
                .any(|call| call.callee == "FLUSH_BLOCK_ONLY")
        );
        assert!(
            hir.calls
                .iter()
                .any(|call| call.callee == "_tr_flush_block")
        );
        let deflate_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "deflate_stored");
        assert!(hir.calls.iter().any(|call| {
            call.enclosing_callable == deflate_idx && call.callee == "_tr_flush_block"
        }));
        assert!(hir.calls.iter().any(|call| {
            call.enclosing_callable == deflate_idx && call.callee == "flush_pending"
        }));
        assert!(
            !hir.calls
                .iter()
                .any(|call| call.callee == "UNKNOWN_MACRO" && !call.function_reference),
            "undefined ALL_CAPS macros are only soft function references"
        );
        assert!(
            !hir.calls
                .iter()
                .any(|call| call.callee == "TRIVIAL_WRAP" && !call.function_reference),
            "trivial ALL_CAPS macros are only soft function references"
        );
    }

    #[test]
    fn isolates_numfmt_and_preserves_detail_and_sfinae_specializations() {
        let source = concat!(
            "namespace fmt {\n",
            "namespace numfmt {\n",
            "namespace detail {\n",
            "constexpr bool is_constant_evaluated() { return false; }\n",
            "}\n",
            "void write_big() { if (numfmt::detail::is_constant_evaluated()) {} }\n",
            "}\n",
            "namespace detail {\n",
            "void* allocate(size_t bytes) { return nullptr; }\n",
            "void vformat_to(int buf, int fmt, int args, int loc) {}\n",
            "template <typename F, typename Enable = void> class file_print_buffer {\n",
            "  explicit file_print_buffer(F*) {}\n",
            "};\n",
            "template <typename F>\n",
            "class file_print_buffer<F, enable_if_t<has_flockfile<F>::value>> {\n",
            "  explicit file_print_buffer(F*) {}\n",
            "};\n",
            "}\n",
            "template <typename T> struct allocator {\n",
            "  T* allocate(size_t count) { return static_cast<T*>(detail::allocate(count)); }\n",
            "};\n",
            "void vformat_to(int out, int loc, int fmt, int args) {\n",
            "  detail::vformat_to(out, fmt, args, loc);\n",
            "}\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let numfmt_ice = hir
            .callables
            .iter()
            .find(|callable| callable.name == "is_constant_evaluated")
            .expect("numfmt is_constant_evaluated");
        assert_eq!(numfmt_ice.owner_type.as_deref(), Some("numfmt"));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "is_constant_evaluated"
                && call.qualifier.as_deref() == Some("numfmt")
                && call.qualifier_is_path
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "allocate"
                && call.qualifier.as_deref() == Some("detail")
                && call.qualifier_is_path
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "vformat_to"
                && call.qualifier.as_deref() == Some("detail")
                && call.qualifier_is_path
        }));
        let fpb_names: Vec<&str> = hir
            .types
            .iter()
            .filter(|decl| decl.name.starts_with("file_print_buffer"))
            .map(|decl| decl.name.as_str())
            .collect();
        assert_eq!(fpb_names, ["file_print_buffer"]);
    }

    #[test]
    fn extracts_catch_subscripts_map_iters_and_pimpl_fields() {
        let source = concat!(
            "using OptionMap = std::unordered_map<std::string, std::shared_ptr<OptionDetails>>;\n",
            "class Table {\n",
            "  struct Rep;\n",
            "  Rep* const rep_;\n",
            "  CompactionStats stats_[4];\n",
            "  OptionMap m_options;\n",
            "  void run(int level) {\n",
            "    stats_[level].Add(level);\n",
            "    auto& store = m_options[level];\n",
            "    store.hash();\n",
            "    for (auto& opt : m_options) { auto& det = opt.second; det->hash(); }\n",
            "    auto iter = m_options.find(\"x\");\n",
            "    iter->second->hash();\n",
            "    try {} catch (const cli::exceptions::exception& exc) { exc.what(); }\n",
            "  }\n",
            "};\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let opt_map = hir
            .types
            .iter()
            .find(|decl| decl.name == "OptionMap")
            .expect("OptionMap alias");
        assert_eq!(
            opt_map.alias_target.as_deref(),
            Some("std::unordered_map<std::string, OptionDetails>")
        );
        let table = hir
            .types
            .iter()
            .find(|decl| decl.name == "Table")
            .expect("Table class");
        assert!(table.fields.iter().any(|field| {
            field.name.as_deref() == Some("rep_") && field.type_name == "Table::Rep"
        }));
        assert!(table.fields.iter().any(|field| {
            field.name.as_deref() == Some("stats_") && field.type_name == "CompactionStats[]"
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "Add" && call.qualifier.as_deref() == Some("this.stats_[level]")
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "store"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "this.m_options[level]".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "det"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "this.m_options[0]".to_owned(),
                    }
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "hash" && call.qualifier.as_deref() == Some("this.m_options[0]")
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "exc"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "cli::exceptions::exception".to_owned(),
                    }
        }));
    }

    #[test]
    fn prefers_std_atomic_over_fallback_and_unwraps_weak_ptr_lock() {
        let source = concat!(
            "namespace sample {\n",
            "#if defined(SAMPLE_NO_ATOMIC_LEVELS)\n",
            "using level_t = details::null_atomic_int;\n",
            "#else\n",
            "using level_t = std::atomic<int>;\n",
            "#endif\n",
            "class async_logger {\n",
            "  std::weak_ptr<details::thread_pool> thread_pool_;\n",
            "  void sink_it_() {\n",
            "    if (auto pool_ptr = thread_pool_.lock()) {\n",
            "      pool_ptr->post_log();\n",
            "    }\n",
            "    thread_pool_.lock()->post_flush();\n",
            "  }\n",
            "};\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let level_t = hir
            .types
            .iter()
            .find(|decl| decl.name == "level_t")
            .expect("level_t alias");
        assert_eq!(level_t.alias_target.as_deref(), Some("std::atomic<int>"));
        assert!(
            level_t
                .fields
                .iter()
                .all(|field| field.type_name == "std::atomic<int>"),
            "fallback null_atomic_int must not remain on level_t: {:?}",
            level_t.fields
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "pool_ptr"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "this.thread_pool_".to_owned(),
                    }
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "post_flush" && call.qualifier.as_deref() == Some("this.thread_pool_")
        }));
    }

    #[test]
    fn prescans_reopened_isolated_namespaces_and_cross_file_nested_calls() {
        let source = concat!(
            "namespace fmt {\n",
            "namespace numfmt {\n",
            "void to_decimal(int x) {}\n",
            "}\n",
            "namespace numfmt {\n",
            "namespace detail {\n",
            "void write(int x) { numfmt::to_decimal(x); }\n",
            "}\n",
            "}\n",
            "void caller() { other_ns::detail::helper(); }\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let to_dec = hir
            .callables
            .iter()
            .find(|callable| callable.name == "to_decimal")
            .expect("to_decimal");
        assert_eq!(to_dec.owner_type.as_deref(), Some("numfmt"));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "helper"
                && call.qualifier.as_deref() == Some("other_ns")
                && call.qualifier_is_path
        }));
    }

    #[test]
    fn extracts_local_classes_alias_nested_types_default_args_and_conversion_ops() {
        let source = concat!(
            "class MemTable {\n",
            "  typedef SkipList<const char*, KeyComparator> Table;\n",
            "  void Get() { Table::Iterator iter; iter.Valid(); }\n",
            "};\n",
            "struct Result {\n",
            "  operator char*() const { return out; }\n",
            "  char* out;\n",
            "};\n",
            "struct Option {\n",
            "  Option(int a, int v = ::ns::make_value<bool>()) {}\n",
            "};\n",
            "void Recover() {\n",
            "  struct LogReporter : public Reporter {\n",
            "    void Corruption() override { Log(); }\n",
            "  };\n",
            "  LogReporter rep;\n",
            "  rep.Corruption();\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "iter"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "SkipList::Iterator".to_owned(),
                    }
        }));
        assert!(hir.callables.iter().any(|callable| {
            callable.owner_type.as_deref() == Some("Result") && callable.name == "operatorchar*"
        }));
        assert!(hir.calls.iter().any(|call| call.callee == "make_value"));
        let local_ty = hir
            .types
            .iter()
            .find(|decl| decl.name == "Recover$LogReporter")
            .expect("function-local struct");
        assert!(
            local_ty
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "Reporter")
        );
        assert!(hir.callables.iter().any(|callable| {
            callable.owner_type.as_deref() == Some("Recover$LogReporter")
                && callable.name == "Corruption"
                && callable.is_virtual == Some(true)
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "rep"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Recover$LogReporter".to_owned(),
                    }
        }));
    }

    #[test]
    fn handles_lua_and_zlib_c_macro_patterns() {
        let source = concat!(
            "#define luaC_condGC(L, pre, pos) { luaC_step(L); }\n",
            "#define luaC_checkGC(L) luaC_condGC(L, (void)0, (void)0)\n",
            "#define luaV_fastget(t, k, res, f, tag) { (tag) = f(t, k, res); }\n",
            "static void checkHeader(LoadState *S) {\n",
            "  checknum(S, int, 1, \"int\");\n",
            "}\n",
            "LClosure *luaU_undump(lua_State *L) {\n",
            "  luaM_growvector(L, f->p, n, sz, Proto *, 10, \"fn\");\n",
            "  luaV_fastget(t, key, res, luaH_getstr, tag);\n",
            "  luaD_pcall(L, f_call, 0);\n",
            "  std::sort(first, last, NewestFirst);\n",
            "  if (GT_OFF(n)) return 0;\n",
            "  return 0;\n",
            "}\n",
        );
        let hir = file(source).expect("valid C should extract");
        assert!(
            hir.callables
                .iter()
                .any(|callable| callable.name == "luaU_undump"),
            "type keyword macro arg must not swallow following function"
        );
        let check_gc = hir
            .callables
            .iter()
            .position(|callable| callable.name == "luaC_checkGC");
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.enclosing_callable == check_gc && call.callee == "luaC_step" })
        );
        assert!(hir.calls.iter().any(|call| {
            call.callee == "luaV_fastget"
                && call.callback_args.iter().any(|arg| arg == "luaH_getstr")
        }));
        assert!(
            hir.calls
                .iter()
                .filter(|call| matches!(call.callee.as_str(), "luaD_pcall" | "sort"))
                .all(|call| call.callback_args.is_empty()),
            "regular C/C++ calls must not emit callback_args"
        );
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.callee == "GT_OFF" && call.function_reference })
        );
    }

    #[test]
    fn extracts_default_param_calls_delegating_ctors_qualified_members_and_anon_functors() {
        let source = concat!(
            "namespace cli {\n",
            "struct Option {\n",
            "  Option(int a, int value = ::cli::value<bool>()) {}\n",
            "};\n",
            "class OptionAdder {\n",
            "  OptionAdder& operator()(int a, int value = ::cli::value<bool>());\n",
            "};\n",
            "OptionAdder& OptionAdder::operator()(int a, int value) { return *this; }\n",
            "}\n",
            "class logger {\n",
            "  logger(int a, int b) {}\n",
            "  logger(int a) : logger(a, 0) {}\n",
            "};\n",
            "class thread_pool {\n",
            "  void worker_loop_() {}\n",
            "  void start() { this->thread_pool::worker_loop_(); }\n",
            "};\n",
            "void parse_specs(format_specs& specs) {\n",
            "  struct {\n",
            "    format_specs& specs;\n",
            "    void operator()(int code) {\n",
            "      report_error(code);\n",
            "      specs.set_type(code);\n",
            "    }\n",
            "  } enter_state{specs};\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let option_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "Option");
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.enclosing_callable == option_idx && call.callee == "value" }),
            "default arg ::cli::value<bool>() must not be shadowed by param `value`"
        );
        let op_idx = hir.callables.iter().position(|callable| {
            callable.owner_type.as_deref() == Some("OptionAdder") && callable.name == "operator()"
        });
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.enclosing_callable == op_idx && call.callee == "value" }),
            "out-of-line definition must inherit prototype default-arg calls"
        );
        assert!(hir.calls.iter().any(|call| {
            call.callee == "logger" && call.qualifier.is_none() && call.arg_count == Some(2)
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "worker_loop_"
                && call.qualifier.as_deref() == Some("thread_pool")
                && call.qualifier_is_path
        }));
        let anon_type = hir
            .types
            .iter()
            .find(|decl| decl.name.starts_with("parse_specs$anon_"))
            .expect("anonymous local struct");
        let anon_op = hir.callables.iter().position(|callable| {
            callable.owner_type.as_deref() == Some(anon_type.name.as_str())
                && callable.name == "operator()"
        });
        assert!(anon_op.is_some(), "anonymous struct operator() extracted");
        assert!(
            hir.calls.iter().any(|call| {
                call.enclosing_callable == anon_op && call.callee == "report_error"
            })
        );
        assert!(hir.calls.iter().any(|call| {
            call.enclosing_callable == anon_op
                && call.callee == "set_type"
                && call.qualifier.as_deref() == Some("this.specs")
        }));
    }

    #[test]
    fn shares_extern_isolated_namespace_and_qualifies_using_decls() {
        let source = concat!(
            "#include \"format.h\"\n",
            "namespace fmt {\n",
            "namespace numfmt {\n",
            "using numfmt::detail::umul128;\n",
            "using numfmt::detail::compute_dec_exp;\n",
            "int hi(int x) { return umul128(x, x); }\n",
            "struct exp_shift_table {\n",
            "  static int make(int b) { return compute_dec_exp(b); }\n",
            "};\n",
            "}\n",
            "namespace numfmt {\n",
            "namespace detail {\n",
            "void helper() {}\n",
            "}\n",
            "}\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        assert!(
            !hir.types.iter().any(|decl| decl.name == "numfmt"),
            "extern isolated namespace must not emit a shadowing duplicate TypeDecl"
        );
        let hi_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "hi")
            .expect("hi callable");
        assert_eq!(hi_fn.owner_type.as_deref(), Some("numfmt"));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "umul128"
                && call.qualifier.as_deref() == Some("numfmt")
                && call.qualifier_is_path
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "compute_dec_exp"
                && call.qualifier.as_deref() == Some("numfmt")
                && call.qualifier_is_path
        }));
    }

    #[test]
    fn preserves_receiver_for_template_method_with_qualified_type_arg() {
        let source = concat!(
            "struct locale_ref {\n",
            "  template <typename Locale> auto get() const -> Locale;\n",
            "};\n",
            "void use(locale_ref loc) {\n",
            "  auto first = loc.get<std::locale>();\n",
            "  auto second = loc.get<detail::locale>();\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let get_calls: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "get")
            .collect();
        assert_eq!(get_calls.len(), 2);
        for call in get_calls {
            assert_eq!(call.qualifier.as_deref(), Some("loc"));
            assert!(!call.qualifier_is_path);
            assert_eq!(call.arg_count, Some(0));
        }
    }

    #[test]
    fn preserves_unnamed_primitive_params_and_resolves_decltype_call_aliases() {
        let source = concat!(
            "namespace fmt {\n",
            "namespace detail {\n",
            "inline void vprint_mojibake(FILE*, string_view, const format_args&, bool) {}\n",
            "template <typename F> struct apple_file { bool init_buffer() { return true; } };\n",
            "template <typename F> struct glibc_file { bool init_buffer() { return true; } };\n",
            "template <typename F> struct fallback_file { bool init_buffer() { return true; } };\n",
            "template <typename F, FMT_ENABLE_IF(sizeof(F::_p) != 0)>\n",
            "auto get_file(F* f, int) -> apple_file<F> { return f; }\n",
            "template <typename F, FMT_ENABLE_IF(sizeof(F::_IO_read_ptr) != 0)>\n",
            "inline auto get_file(F* f, int) -> glibc_file<F> { return f; }\n",
            "inline auto get_file(FILE* f, ...) -> fallback_file<FILE> { return f; }\n",
            "using file_ref = decltype(get_file(static_cast<FILE*>(nullptr), 0));\n",
            "}\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let mojibake = hir
            .callables
            .iter()
            .find(|callable| callable.name == "vprint_mojibake")
            .expect("vprint_mojibake should be extracted");
        assert_eq!(mojibake.params.len(), 4);
        let file_ref = hir
            .types
            .iter()
            .find(|decl| decl.name == "file_ref")
            .expect("file_ref alias should be extracted");
        let targets: Vec<&str> = file_ref
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(
            targets,
            ["apple_file<F>", "glibc_file<F>", "fallback_file<FILE>"]
        );
    }

    #[test]
    fn neutralizes_asm_macros_branch_attributes_and_trait_primitive_args() {
        let source = concat!(
            "namespace fmt {\n",
            "namespace detail {\n",
            "template <typename Float> void to_decimal_big(Float value) {\n",
            "  if (!is_normal(value)) [[FMT_ZMIJ_UNLIKELY]] {\n",
            "    return;\n",
            "  }\n",
            "  FMT_ZMIJ_ASM((\"\" : \"+r\"(value)));\n",
            "  pow10::compute(value);\n",
            "}\n",
            "template <typename Char> void write2digits(Char* out, size_t value) {\n",
            "  if (!is_constant_evaluated() && std::is_same<Char, char>::value && !FMT_OPTIMIZE_SIZE) {\n",
            "    memcpy(out, digits2(value), 2);\n",
            "    return;\n",
            "  }\n",
            "}\n",
            "}\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let to_dec = hir
            .callables
            .iter()
            .position(|callable| callable.name == "to_decimal_big");
        assert!(to_dec.is_some());
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.enclosing_callable == to_dec && call.callee == "compute" })
        );
        let write2 = hir
            .callables
            .iter()
            .position(|callable| callable.name == "write2digits");
        assert!(write2.is_some());
        assert!(hir.calls.iter().any(|call| {
            call.enclosing_callable == write2 && call.callee == "is_constant_evaluated"
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.enclosing_callable == write2 && call.callee == "digits2" })
        );
    }

    #[test]
    fn prefers_workspace_target_for_conditional_namespace_aliases() {
        let source = concat!(
            "#ifdef USE_STD_FORMAT\n",
            "namespace fmt_lib = std;\n",
            "#else\n",
            "namespace fmt_lib = fmt;\n",
            "#endif\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let aliases: Vec<(&str, Option<&str>)> = hir
            .imports
            .iter()
            .map(|imp| (imp.path.as_str(), imp.alias.as_deref()))
            .collect();
        assert_eq!(aliases, [("fmt", Some("fmt_lib"))]);
    }

    #[test]
    fn records_arrow_operator_return_type_as_embedded_base() {
        let source = concat!(
            "template <typename T>\n",
            "class LazyBox {\n",
            "public:\n",
            "    T* operator->() { return ptr_; }\n",
            "private:\n",
            "    T* ptr_;\n",
            "};\n",
            "class Handle {\n",
            "public:\n",
            "    Target* operator->() const;\n",
            "};\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let embedded = |name: &str| -> Vec<&str> {
            hir.types
                .iter()
                .find(|ty| ty.name == name)
                .map_or_else(Vec::new, |ty| {
                    ty.fields
                        .iter()
                        .filter(|field| field.name.is_none())
                        .map(|field| field.type_name.as_str())
                        .collect()
                })
        };
        assert_eq!(embedded("LazyBox"), vec!["T"]);
        assert_eq!(embedded("Handle"), vec!["Target"]);
    }

    #[test]
    fn emits_using_imports_and_keeps_external_qualified_call_receivers() {
        let source = concat!(
            "using namespace kv::v1;\n",
            "using kv::v1::Store;\n",
            "namespace ws {\n",
            "struct LocalSvc { static void Ping() {} };\n",
            "void run() {\n",
            "  using namespace extra::v2;\n",
            "  auto stub = kv::v1::Store::NewStub(ch);\n",
            "  auto s2 = Store::NewStub(ch);\n",
            "  kv::v1::Admin::NewStub(ch)->Get();\n",
            "  ws::LocalSvc::Ping();\n",
            "  ext::LocalSvc::Ping();\n",
            "}\n",
            "}\n",
        );
        let hir = file(source).expect("valid C++ should extract");
        let imports: Vec<(&str, Option<&str>, bool)> = hir
            .imports
            .iter()
            .map(|imp| (imp.path.as_str(), imp.symbol.as_deref(), imp.is_glob))
            .collect();
        assert_eq!(
            imports,
            [
                ("kv::v1", None, true),
                ("kv::v1", Some("Store"), false),
                ("extra::v2", None, true),
            ]
        );
        assert!(hir.calls.iter().any(|call| {
            call.callee == "NewStub"
                && call.qualifier.as_deref() == Some("kv::v1::Store")
                && call.qualifier_is_path
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "NewStub"
                && call.qualifier.as_deref() == Some("Store")
                && call.qualifier_is_path
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "Get" && call.qualifier.as_deref() == Some("kv::v1::Admin::NewStub(_)")
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "Ping"
                && call.qualifier.as_deref() == Some("LocalSvc")
                && call.qualifier_is_path
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "stub"
                && matches!(&binding.source, BindingSource::CallReturn { expr, return_index: 0 }
                    if expr == "kv::v1::Store::NewStub(_)")
        }));
    }
}
