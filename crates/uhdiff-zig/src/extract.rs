//! Lowers a parsed Zig CST into the language-agnostic [`hir::File`].
//!
//! Zig resolves every name lexically, and files are imported as opaque struct values
//! (`const posix = @import("../posix.zig");`). The extractor keeps a lexical symbol table
//! of every `const` alias it sees and rewrites call qualifiers, binding sources and type
//! strings into the forms the core resolver understands:
//!
//! - `std` / `builtin` rooted paths stay fully qualified (`std.debug.assert`) and resolve
//!   through a synthetic `std` import to stdlib boundaries.
//! - Paths through a file module or a comptime type parameter collapse to the type they
//!   name (`xev.Loop.init` -> qualifier `Loop`, `*xev.Loop` -> `Loop`).
//! - `@This()` aliases (`const Self = @This();`) resolve to the enclosing container.
//! - Direct calls of a module-level function through a module alias (`posix.socket()`)
//!   become function-value calls so the core resolves them to a free function by name
//!   without treating them as methods of the caller's own type.

use alloc::collections::{BTreeMap, BTreeSet};
use core::num::NonZeroU16;
use std::path::Path as FsPath;

use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, Import, Param, TypeDecl,
    TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, Span};

use crate::ast::{
    AstNode, TreeCursor, VarDeclParts, fields, find_named_child, first_builtin_arg,
    first_named_child, fn_parts, for_each_builtin_arg, for_each_call_arg, for_each_child,
    for_each_named_child, for_each_named_child_cursor, kinds, last_named_child, parse_with,
    two_fields, var_decl_parts,
};

/// Parses Zig source text and lowers it into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Zig Tree-sitter parser cannot be initialized or
/// fails to return a syntax tree.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    parse_with(source, |tree| {
        let root = AstNode::new(tree.root_node());
        let mut ctx = Ctx::new(source, root.span());
        ctx.lower_root(root);
        ctx.hir
    })
}

/// What a name or expression statically refers to.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Path {
    /// A `std` / `builtin` rooted path, fully qualified (`std.posix.close`).
    Std(String),
    /// A path rooted at an external package import alias (`dep.Thing`).
    Dep(String),
    /// A workspace container type, by short name.
    Type(String),
    /// A non-type member (function or constant) of a workspace type: `(type, member)`.
    Member(String, String),
    /// Lowercase members reached through an opaque file module or namespace.
    Module(Vec<String>),
    /// A comptime type parameter (`comptime T: type`, `anytype`).
    Param(String),
    /// An alias to a free function extracted from an anonymous container (`const f = struct { fn g() ... }.g;`).
    FnAlias(String),
    /// A runtime value expression, in core-friendly text form (`self.loop`, `init()`).
    Raw(String),
    /// Not statically classifiable.
    Unknown,
}

/// The type function whose body is currently being lowered.
#[derive(Debug, Clone)]
struct TypeFn {
    /// Name of the function (`fn Intrusive(comptime T: type) type`).
    name: String,
    /// Name of the local container the body returns (`return Self;`), if any.
    returned: Option<String>,
    /// The function's comptime `type` parameters.
    type_params: Vec<String>,
}

/// Lowered parameter list of a Zig function declaration.
struct LoweredFnParams {
    /// Lexical bindings introduced by the parameters.
    frame: BTreeMap<String, Path>,
    /// HIR parameters in declaration order.
    params: Vec<Param>,
    /// Names of comptime `type` parameters.
    type_params: Vec<String>,
    /// Typed value parameters `(name, type_name, span)`.
    value_params: Vec<(String, String, Span)>,
}

/// How payload captures (`|x|`) of a control-flow node are typed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PayloadKind {
    /// `for (items) |item|`: elements of the iterated collections.
    For,
    /// `if (opt) |val|` / `while (it) |node|`: the unwrapped condition value.
    Cond,
    /// `switch (expr) { .tag => |val| ... }`: the tagged union field `expr.tag`.
    Switch,
    /// `catch |err|`, `else |err|`: untyped.
    Plain,
}

/// Lowering state for one file.
#[derive(Debug)]
struct Ctx<'src> {
    /// Source text of the file.
    src: &'src str,
    /// Span of the whole file (scope of file-level bindings).
    file_span: Span,
    /// HIR being built.
    hir: hir::File,
    /// Lexical symbol frames, innermost last.
    frames: Vec<BTreeMap<String, Path>>,
    /// Enclosing containers, innermost last (`None` for a namespace-only file root or an
    /// anonymous container).
    containers: Vec<Option<String>>,
    /// Names of free functions declared at the file root.
    file_fns: BTreeSet<String>,
    /// Names of every named container declared anywhere in the file.
    container_names: BTreeSet<String>,
    /// Names of the type functions (`fn Name(...) type`) declared anywhere in the file.
    type_fns: BTreeSet<String>,
    /// Names of function-value bindings already emitted for module function calls.
    fn_value_bindings: BTreeSet<String>,
    /// Aliases of imports already emitted.
    import_aliases: BTreeSet<String>,
    /// Local names bound to relative file imports (`const queue = @import("queue.zig");`).
    file_aliases: BTreeSet<String>,
    /// Local names bound to relative file imports: alias -> relative import path.
    file_import_targets: BTreeMap<String, String>,
    /// The type function whose body is being lowered, if any.
    type_fn: Option<TypeFn>,
    /// Scoped file-member imports (`const name = @import("file.zig").member;`), aligned with `frames`.
    member_import_frames: Vec<BTreeMap<String, (String, String)>>,
    /// Indirect module/type aliases (`const Io = std.Io;`): alias -> expanded dotted path.
    alias_chains: BTreeMap<String, String>,
    /// Synthetic disambiguation type aliases already emitted for ambiguous `mod.Type.Sub` paths.
    synth_type_aliases: BTreeSet<String>,
}

impl<'src> Ctx<'src> {
    /// Creates empty lowering state for `src`.
    fn new(src: &'src str, file_span: Span) -> Self {
        Self {
            src,
            file_span,
            hir: hir::File::default(),
            frames: Vec::new(),
            containers: Vec::new(),
            file_fns: BTreeSet::new(),
            container_names: BTreeSet::new(),
            type_fns: BTreeSet::new(),
            fn_value_bindings: BTreeSet::new(),
            import_aliases: BTreeSet::new(),
            file_aliases: BTreeSet::new(),
            file_import_targets: BTreeMap::new(),
            type_fn: None,
            member_import_frames: Vec::new(),
            alias_chains: BTreeMap::new(),
            synth_type_aliases: BTreeSet::new(),
        }
    }

    /// Pushes a new lexical symbol frame and matching member-import frame.
    fn push_frame(&mut self, frame: BTreeMap<String, Path>) {
        self.frames.push(frame);
        self.member_import_frames.push(BTreeMap::new());
    }

    /// Pops the innermost lexical symbol frame and matching member-import frame.
    fn pop_frame(&mut self) {
        let _frame = self.frames.pop();
        let _imports = self.member_import_frames.pop();
    }

    /// Looks up a scoped member import (`const X = @import("f.zig").M;`).
    fn lookup_member_import(&self, name: &str) -> Option<(String, String)> {
        self.member_import_frames
            .iter()
            .rev()
            .find_map(|frame| frame.get(name).cloned())
    }

    /// Returns the source text of `node`.
    fn text(&self, node: AstNode<'_>) -> &'src str {
        node.text(self.src)
    }

    /// Returns the text of the field `field_id` of `node`, if present.
    fn field_text(&self, node: AstNode<'_>, field_id: u16) -> Option<&'src str> {
        node.child_by_field_id(field_id)
            .map(|child| self.text(child))
    }

    // ---------------------------------------------------------------------------------
    // Containers
    // ---------------------------------------------------------------------------------

    /// Lowers the file root: either a file-as-struct (`const Self = @This();` plus
    /// top-level fields) or a plain namespace of declarations.
    fn lower_root(&mut self, root: AstNode<'_>) {
        let mut cursor = root.walk();
        self.collect_container_names_cursor(&mut cursor);
        let file_struct = self.file_struct_name(root);
        if file_struct.is_none() {
            let ks = kinds();
            let name_field = fields().name;
            for_each_named_child(root, |child| {
                if child.kind_id() == ks.function_declaration
                    && let Some(name) = self.field_text(child, name_field)
                {
                    let _: bool = self.file_fns.insert(name.to_owned());
                }
            });
        }
        self.lower_container(root, file_struct.as_deref(), Vec::new(), None);
    }

    /// Records the names of all `const Name = struct/enum/union/opaque {...}` declarations
    /// using a single reusable [`TreeCursor`].
    fn collect_container_names_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        let node = AstNode::new(cursor.node());
        let kind = node.kind_id();
        let ks = kinds();
        if ks.is_walk_leaf(kind) {
            return;
        }
        if kind == ks.variable_declaration {
            let parts = var_decl_parts(node);
            if let (Some(name), Some(value)) = (parts.name, parts.value) {
                let val_kind = value.kind_id();
                if ks.is_container_kind(val_kind)
                    || (is_type_name(self.text(name))
                        && (self.is_error_set_merge(value) || val_kind == ks.switch_expression))
                {
                    let _: bool = self.container_names.insert(self.text(name).to_owned());
                }
            }
        } else if kind == ks.function_declaration {
            let fs = fields();
            let (name_node, ret_node) = two_fields(node, fs.name, fs.type_);
            if let Some(name) = name_node
                && ret_node.is_some_and(|ret| self.text(ret) == "type")
            {
                let _: bool = self.type_fns.insert(self.text(name).to_owned());
            }
        } else {
            // Other nodes may contain nested declarations.
        }
        for_each_named_child_cursor(cursor, |child| self.collect_container_names_cursor(child));
    }

    /// Returns the file-struct name if the file root declares fields and names itself
    /// with `const Name = @This();`.
    fn file_struct_name(&self, root: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let mut has_field = false;
        let mut this_name = None;
        for_each_named_child(root, |child| {
            let kind = child.kind_id();
            if kind == ks.container_field {
                has_field = true;
            } else if this_name.is_none() && kind == ks.variable_declaration {
                let parts = var_decl_parts(child);
                if let (Some(name), Some(value)) = (parts.name, parts.value)
                    && value.kind_id() == ks.builtin_function
                    && self.builtin_name(value) == "@This"
                {
                    this_name = Some(self.text(name).to_owned());
                }
            } else {
                // Other top-level node.
            }
        });
        has_field.then_some(this_name).flatten()
    }

    /// Lowers a named container (or the file root when `name` is `None`): fields,
    /// member functions, nested declarations and tests.
    fn lower_container(
        &mut self,
        node: AstNode<'_>,
        name: Option<&str>,
        type_params: Vec<String>,
        enclosing_caller: Option<usize>,
    ) {
        let ks = kinds();
        let qualified = self.qualified_container_name(name);
        self.containers.push(qualified.clone());
        self.push_frame(BTreeMap::new());
        self.prescan_fns(node, qualified.as_deref());
        self.prescan_decls(node);

        let saved_type_fn = self.type_fn.take();
        let mut fields_out = Vec::new();
        let mut methods = Vec::new();
        if node.kind_id() == ks.union_declaration
            && let Some(tag) = find_named_child(node, |child| {
                let kid = child.kind_id();
                kid == ks.identifier || kid == ks.field_expression
            })
        {
            // `union(Tag)`: the tag enum is a component type, under a name no field access can use.
            let tag_type = self.type_text(tag);
            if is_workspace_type_text(&tag_type) {
                fields_out.push(Field::new(Some("(tag)".to_owned()), tag_type, tag.span()));
            }
        }
        for_each_named_child(node, |child| {
            let kid = child.kind_id();
            if kid == ks.container_field {
                if let Some(caller) = enclosing_caller
                    && let Some(ty) = child.child_by_field_id(fields().type_)
                {
                    self.walk(ty, caller, ty.span());
                }
                self.lower_field(
                    child,
                    (node.kind_id() == ks.enum_declaration)
                        .then_some(qualified.as_deref())
                        .flatten(),
                    &mut fields_out,
                    enclosing_caller,
                );
            } else if kid == ks.function_declaration {
                if let Some(method) = self.lower_fn(child, qualified.as_deref()) {
                    methods.push(method);
                }
            } else if kid == ks.variable_declaration {
                self.lower_member_decl(child, &mut fields_out, enclosing_caller);
            } else if kid == ks.test_declaration {
                self.lower_test(child);
            } else {
                // Other container child (comments, etc.).
            }
        });
        self.type_fn = saved_type_fn;

        self.pop_frame();
        let _container = self.containers.pop();
        if let Some(type_name) = qualified {
            self.hir.types.push(TypeDecl::new(
                type_name,
                container_kind(node, self.text(node)),
                type_params,
                fields_out,
                methods,
                None,
                node.span(),
            ));
        }
    }

    /// Returns the qualified name `Outer.Inner` of a container nested in named containers
    /// (the file-as-struct root is left out, as in `ThreadPool.zig::Node.Buffer`).
    fn qualified_container_name(&self, name: Option<&str>) -> Option<String> {
        let inner = name?;
        if self.containers.len() <= 1 || self.containers.iter().skip(1).any(Option::is_none) {
            return Some(inner.to_owned());
        }
        self.containers
            .last()
            .and_then(Option::as_deref)
            .map_or_else(
                || Some(inner.to_owned()),
                |parent| Some(format!("{parent}.{inner}")),
            )
    }

    /// Binds the container's function names in its frame so that a bare call from a nested
    /// container (`superset(tag)` inside `Dynamic.Loop.init`) names the declaring container.
    fn prescan_fns(&mut self, node: AstNode<'_>, owner: Option<&str>) {
        let Some(owner_name) = owner.filter(|name| !matches!(*name, "Self" | "self" | "this"))
        else {
            return;
        };
        let ks = kinds();
        let name_field = fields().name;
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.function_declaration
                && let Some(fn_name) = self.field_text(child, name_field)
                && let Some(frame) = self.frames.last_mut()
            {
                let _previous = frame.insert(
                    fn_name.to_owned(),
                    Path::Member(owner_name.to_owned(), fn_name.to_owned()),
                );
            }
        });
    }

    /// Returns `true` for an instantiation of a type function declared in this file
    /// (`KeyValue([]const u8, strHash)`), which names a type rather than a runtime value.
    fn is_local_type_instance(&self, node: AstNode<'_>) -> bool {
        let ks = kinds();
        node.kind_id() == ks.call_expression
            && node
                .child_by_field_id(fields().function)
                .is_some_and(|function| {
                    function.kind_id() == ks.identifier
                        && self.type_fns.contains(self.text(function))
                })
    }

    /// Returns `true` for an error-set merge (`A || B || error{...}`).
    fn is_error_set_merge(&self, node: AstNode<'_>) -> bool {
        node.kind_id() == kinds().binary_expression
            && self.field_text(node, fields().operator) == Some("||")
    }

    /// Lowers `const E = A || mod.B || error{...};` as an error-set type whose merged
    /// project error sets are component types.
    fn lower_error_set_merge(
        &self,
        decl: AstNode<'_>,
        value: AstNode<'_>,
        name: String,
    ) -> TypeDecl {
        let ks = kinds();
        let fs = fields();
        let mut fields_out = Vec::new();
        let mut pending = vec![value];
        while let Some(operand) = pending.pop() {
            if self.is_error_set_merge(operand) {
                let (left, right) = two_fields(operand, fs.left, fs.right);
                if let Some(right_node) = right {
                    pending.push(right_node);
                }
                if let Some(left_node) = left {
                    pending.push(left_node);
                }
                continue;
            }
            let kid = operand.kind_id();
            if kid == ks.identifier || kid == ks.field_expression {
                let merged = self.type_text(operand);
                if is_workspace_type_text(&merged) {
                    fields_out.push(Field::new(
                        Some("(merge)".to_owned()),
                        merged,
                        operand.span(),
                    ));
                }
            }
        }
        TypeDecl::new(
            name,
            TypeKind::Enum,
            Vec::new(),
            fields_out,
            Vec::new(),
            None,
            decl.span(),
        )
    }

    /// Lowers `const Loop = switch (...) { .kqueue => KQueue(WSH), .epoll => EPoll(WSH) };`.
    /// A single-arm switch lowers as a direct alias; a multi-arm switch puts every arm in
    /// embedded `fields` with `alias_target: None` so all platform arms resolve equally as
    /// `possible` rather than one arm winning deterministically.
    fn lower_type_switch(
        decl: AstNode<'_>,
        arms: Vec<(String, Span)>,
        name: String,
    ) -> Option<TypeDecl> {
        if arms.is_empty() {
            return None;
        }
        if arms.len() == 1 {
            let (only_type, _) = arms.into_iter().next()?;
            return Some(TypeDecl::new(
                name,
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some(only_type),
                decl.span(),
            ));
        }
        let fields_out: Vec<Field> = arms
            .into_iter()
            .map(|(arm_type, arm_span)| Field::new(None, arm_type, arm_span))
            .collect();
        Some(TypeDecl::new(
            name,
            TypeKind::Alias,
            Vec::new(),
            fields_out,
            Vec::new(),
            None,
            decl.span(),
        ))
    }

    /// Returns the distinct non-trivial arm type texts `(type_name, span)` of a comptime
    /// `switch_expression` used as a type alias.
    fn switch_arm_types(&self, node: AstNode<'_>) -> Vec<(String, Span)> {
        let ks = kinds();
        if node.kind_id() != ks.switch_expression {
            return Vec::new();
        }
        let mut out: Vec<(String, Span)> = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() != ks.switch_case {
                return;
            }
            let Some(body) = switch_case_body(child) else {
                return;
            };
            let arm_type = self.type_text(body);
            if arm_type.is_empty() || matches!(arm_type.as_str(), "void" | "noreturn") {
                return;
            }
            if !out.iter().any(|(existing, _span)| existing == &arm_type) {
                out.push((arm_type, body.span()));
            }
        });
        out
    }

    /// Fills the innermost frame with the container's `const`/`var` declarations, in two
    /// passes so that aliases may refer to declarations that appear later.
    fn prescan_decls(&mut self, node: AstNode<'_>) {
        let var_decl_kind = kinds().variable_declaration;
        let mut decls = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == var_decl_kind {
                decls.push(var_decl_parts(child));
            }
        });
        for _pass in 0_u8..2_u8 {
            for &parts in &decls {
                let Some(name_node) = parts.name else {
                    continue;
                };
                let name = self.text(name_node).to_owned();
                let path = parts.value.map_or_else(
                    || Path::Raw(name.clone()),
                    |value| self.decl_path(parts.is_pub, &name, value),
                );
                if let Some(frame) = self.frames.last_mut() {
                    let _previous = frame.insert(name, path);
                }
            }
        }
    }

    /// Lowers a container member `const`/`var` declaration: nested containers, type
    /// aliases and container-level runtime values (global bindings).
    fn lower_member_decl(
        &mut self,
        node: AstNode<'_>,
        fields_out: &mut Vec<Field>,
        enclosing_caller: Option<usize>,
    ) {
        let parts = var_decl_parts(node);
        let Some(name_node) = parts.name else {
            return;
        };
        let name = self.text(name_node).to_owned();
        let Some(value) = parts.value else {
            return;
        };
        if let Some(caller) = enclosing_caller {
            if let Some(ty) = parts.ty {
                self.walk(ty, caller, ty.span());
            }
            if !kinds().is_container_kind(value.kind_id()) {
                self.walk(value, caller, value.span());
            }
        }
        let type_name = self
            .qualified_container_name(Some(&name))
            .unwrap_or_else(|| name.clone());
        let nested_in_type = self.containers.last().is_some_and(Option::is_some);
        let ks = kinds();
        let val_kind = value.kind_id();
        if ks.is_container_kind(val_kind) {
            if nested_in_type {
                fields_out.push(Field::new(Some(name.clone()), type_name, node.span()));
            }
            self.lower_container(value, Some(&name), Vec::new(), enclosing_caller);
            return;
        }
        if self.is_local_type_instance(value) {
            let alias_target = self.type_text(value);
            if !alias_target.is_empty() {
                let span = node.span();
                let arg_fields = self
                    .generic_type_args(value)
                    .into_iter()
                    .map(|arg| Field::new(None, arg, span))
                    .collect();
                if nested_in_type {
                    fields_out.push(Field::new(Some(name), type_name.clone(), span));
                }
                self.hir.types.push(TypeDecl::new(
                    type_name,
                    TypeKind::Alias,
                    Vec::new(),
                    arg_fields,
                    Vec::new(),
                    Some(alias_target),
                    span,
                ));
            }
            return;
        }
        if is_type_name(&name) && self.is_error_set_merge(value) {
            let merged = self.lower_error_set_merge(node, value, type_name);
            self.hir.types.push(merged);
            return;
        }
        if is_type_name(&name) && val_kind == ks.switch_expression {
            let mut has_inline_container = false;
            for_each_named_child(value, |child| {
                if child.kind_id() == ks.switch_case
                    && let Some(body) = switch_case_body(child)
                    && ks.is_container_kind(body.kind_id())
                {
                    has_inline_container = true;
                    self.lower_container(body, Some(&name), Vec::new(), enclosing_caller);
                }
            });
            if has_inline_container && nested_in_type {
                fields_out.push(Field::new(Some(name), type_name, node.span()));
                return;
            }
            let arms = self.switch_arm_types(value);
            if let Some(alias) = Self::lower_type_switch(node, arms, type_name) {
                self.hir.types.push(alias);
            }
            return;
        }
        if val_kind == ks.builtin_function && self.builtin_name(value) == "@import" {
            if nested_in_type {
                self.lower_member_import_field(node, name, value, fields_out);
            }
            return;
        }
        if self.lower_reexport_type_alias(node, parts.is_pub, &name, &type_name, value) {
            if nested_in_type {
                fields_out.push(Field::new(Some(name), type_name, node.span()));
            }
            return;
        }
        self.lower_member_binding_or_alias(
            node,
            parts,
            name,
            type_name,
            fields_out,
            nested_in_type,
        );
    }

    /// Records a container-member `@import("sub.zig")` as a value-typed field on the
    /// enclosing container so dotted chains (`Hub.Worker`) step through it.
    fn lower_member_import_field(
        &mut self,
        node: AstNode<'_>,
        name: String,
        value: AstNode<'_>,
        fields_out: &mut Vec<Field>,
    ) {
        let target = self.import_target(value);
        if !has_zig_ext(&target) {
            return;
        }
        let is_file_struct = FsPath::new(&target)
            .file_stem()
            .and_then(|stem| stem.to_str())
            .is_some_and(|stem| stem_matches_type_name(stem, &name));
        let synth_alias = if is_file_struct {
            self.sym_import_alias(&target, &name, value.span())
        } else {
            self.type_import_alias(&target, value.span())
        };
        fields_out.push(Field::from_value(
            name,
            BindingSource::Alias {
                target: synth_alias,
            },
            node.span(),
        ));
    }

    /// Lowers a container member that is either a local type alias (`const State = Self.State;`),
    /// a mixin method re-export (`pub const f = Mixin(@This()).f;`), or a container-level runtime binding.
    fn lower_member_binding_or_alias(
        &mut self,
        node: AstNode<'_>,
        parts: VarDeclParts<'_>,
        name: String,
        type_name: String,
        fields_out: &mut Vec<Field>,
        nested_in_type: bool,
    ) {
        let Some(value) = parts.value else {
            return;
        };
        let ks = kinds();
        if nested_in_type && self.try_embed_mixin_method(node, &name, value, fields_out) {
            return;
        }
        match self.lookup(&name) {
            Path::Type(target) => {
                let val_kind = value.kind_id();
                if target != type_name
                    && (val_kind == ks.identifier
                        || val_kind == ks.field_expression
                        || val_kind == ks.call_expression
                        || val_kind == ks.if_expression
                        || val_kind == ks.if_statement
                        || val_kind == ks.if_type_expression
                        || val_kind == ks.block
                        || val_kind == ks.block_expression
                        || val_kind == ks.labeled_statement
                        || val_kind == ks.labeled_type_expression)
                {
                    let raw_target = self.type_text(value);
                    if !raw_target.is_empty() {
                        let span = node.span();
                        let alias_target = self.module_chain_type_alias(raw_target, span);
                        if parts.is_pub || !self.is_multi_hop_file_type(&alias_target) {
                            if nested_in_type {
                                fields_out.push(Field::new(Some(name), alias_target.clone(), span));
                            }
                            self.hir.types.push(TypeDecl::new(
                                type_name,
                                TypeKind::Alias,
                                Vec::new(),
                                Vec::new(),
                                Vec::new(),
                                Some(alias_target),
                                span,
                            ));
                        }
                    }
                }
            }
            Path::Raw(_) => {
                if parts.ty.is_none()
                    && let Some(fn_ret) = self.fn_ptr_return_type(value)
                {
                    self.hir.types.push(TypeDecl::new(
                        type_name,
                        TypeKind::Alias,
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Some(format!("fn() {fn_ret}")),
                        node.span(),
                    ));
                    return;
                }
                let source = if let Some(type_node) = parts.ty {
                    self.explicit_binding_source(self.type_text(type_node))
                } else if value.kind_id() == ks.identifier
                    && self.file_fns.contains(self.text(value))
                {
                    Some(BindingSource::FunctionValue {
                        target: self.text(value).to_owned(),
                    })
                } else {
                    self.value_source(value)
                };
                if let Some(binding_source) = source {
                    self.hir.bindings.push(Binding::new(
                        name,
                        binding_source,
                        None,
                        self.file_span,
                        node.span(),
                    ));
                }
            }
            Path::Std(_)
            | Path::Dep(_)
            | Path::Member(_, _)
            | Path::Module(_)
            | Path::Param(_)
            | Path::FnAlias(_)
            | Path::Unknown => {}
        }
    }

    /// Records an unnamed embedded field for a mixin method re-export
    /// (`pub const check = Mixin(@This()).check;`), returning `true` if matched.
    fn try_embed_mixin_method(
        &self,
        node: AstNode<'_>,
        name: &str,
        value: AstNode<'_>,
        fields_out: &mut Vec<Field>,
    ) -> bool {
        let ks = kinds();
        if value.kind_id() != ks.field_expression || is_type_name(name) {
            return false;
        }
        let (Some(object), Some(member_node)) = two_fields(value, fields().object, fields().member)
        else {
            return false;
        };
        if object.kind_id() != ks.call_expression || is_type_name(self.text(member_node)) {
            return false;
        }
        let Path::Type(mixin_type) = self.resolve(object) else {
            return false;
        };
        if !fields_out
            .iter()
            .any(|fd| fd.name.is_none() && fd.type_name == mixin_type)
        {
            fields_out.push(Field::new(None, mixin_type, node.span()));
        }
        true
    }

    /// Emits a [`TypeDecl`] alias for re-exported or module-alias type bindings
    /// (`pub const Url = @import("url.zig").Url;`, `const Request = httpz.Request;`).
    fn lower_reexport_type_alias(
        &mut self,
        node: AstNode<'_>,
        is_public: bool,
        name: &str,
        type_name: &str,
        value: AstNode<'_>,
    ) -> bool {
        let ks = kinds();
        if value.kind_id() != ks.field_expression || !is_type_name(name) {
            return false;
        }
        let fs = fields();
        let (Some(object), Some(member_node)) = two_fields(value, fs.object, fs.member) else {
            return false;
        };
        let member = self.text(member_node);
        if !is_type_name(member) {
            return false;
        }
        let obj_kind = object.kind_id();
        let alias_target =
            if obj_kind == ks.builtin_function && self.builtin_name(object) == "@import" {
                if !is_public {
                    return false;
                }
                let target = self.import_target(object);
                if !has_zig_ext(&target) {
                    return false;
                }
                let file_alias = self.type_import_alias(&target, value.span());
                format!("{file_alias}.{member}")
            } else if let Some((target, segments)) = self.inline_import_chain(value)
                && segments.len() >= 2
            {
                if !is_public {
                    return false;
                }
                self.sym_import_alias(&target, &segments.join("."), value.span())
            } else if obj_kind == ks.identifier {
                let mod_alias = self.text(object);
                if self.file_import_targets.contains_key(mod_alias)
                    && matches!(self.lookup(mod_alias), Path::Module(_) | Path::Type(_))
                {
                    format!("{mod_alias}.{member}")
                } else {
                    return false;
                }
            } else {
                return false;
            };
        self.hir.types.push(TypeDecl::new(
            type_name.to_owned(),
            TypeKind::Alias,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Some(alias_target.clone()),
            node.span(),
        ));
        if self.frames.len() == 1 {
            let _prev = self
                .alias_chains
                .insert(name.to_owned(), alias_target.clone());
            self.hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::FieldAccess { expr: alias_target },
                None,
                self.file_span,
                node.span(),
            ));
        }
        true
    }

    /// Lowers a `container_field` (`name: Type = default`, or an enum variant `name`) into
    /// [`Field`]s: the declared type first, then any type arguments of a generic instantiation.
    /// Inline anonymous containers (`protocol: union(enum) { http: *HTTPConn }`) are lowered
    /// as nested types.
    fn lower_field(
        &mut self,
        node: AstNode<'_>,
        enclosing_enum: Option<&str>,
        fields_out: &mut Vec<Field>,
        enclosing_caller: Option<usize>,
    ) {
        let fs = fields();
        let (Some(name_node), type_node_opt) = two_fields(node, fs.name, fs.type_) else {
            return;
        };
        let name = self.text(name_node);
        let span = node.span();
        let Some(type_node) = type_node_opt else {
            if let Some(enum_name) = enclosing_enum {
                fields_out.push(Field::new(
                    Some(name.to_owned()),
                    enum_name.to_owned(),
                    span,
                ));
            }
            return;
        };
        if let Some((inline_container, is_slice)) = unwrap_inline_container(type_node) {
            let inline_name = self
                .qualified_container_name(Some(name))
                .unwrap_or_else(|| name.to_owned());
            self.lower_container(inline_container, Some(name), Vec::new(), enclosing_caller);
            let field_ty = if is_slice {
                format!("[]{inline_name}")
            } else {
                inline_name
            };
            fields_out.push(Field::new(Some(name.to_owned()), field_ty, span));
            return;
        }
        if type_node.kind_id() == kinds().builtin_function
            && self.builtin_name(type_node) == "@TypeOf"
            && let Some(arg) = first_builtin_arg(type_node)
            && let Some(source) = self.value_source(arg)
        {
            fields_out.push(Field::from_value(name.to_owned(), source, span));
            return;
        }
        let raw_type_name = self.type_text(type_node);
        if raw_type_name.is_empty() {
            return;
        }
        let type_name = if raw_type_name.starts_with("[]") {
            self.module_chain_type_alias(raw_type_name, span)
        } else {
            raw_type_name
        };
        if self.is_multi_hop_file_type(&type_name) {
            let resolved_type = self.module_chain_type_alias(type_name.clone(), span);
            let source = if resolved_type == type_name {
                BindingSource::FieldAccess { expr: type_name }
            } else {
                BindingSource::OrFallback {
                    declared: Some(resolved_type),
                    fallback: Box::new(BindingSource::FieldAccess { expr: type_name }),
                }
            };
            fields_out.push(Field::from_value(name.to_owned(), source, span));
        } else if !type_name.starts_with('[')
            && !type_name.contains('[')
            && let Some((root, _)) = type_name.split_once('.')
            && self.file_aliases.contains(root)
            && !self.alias_chains.contains_key(root)
        {
            fields_out.push(Field::from_value(
                name.to_owned(),
                BindingSource::OrFallback {
                    declared: Some(type_name.clone()),
                    fallback: Box::new(BindingSource::FieldAccess { expr: type_name }),
                },
                span,
            ));
        } else {
            fields_out.push(Field::new(Some(name.to_owned()), type_name, span));
        }
        for arg in self.generic_type_args(type_node) {
            fields_out.push(Field::new(Some(name.to_owned()), arg, span));
        }
    }

    /// Returns the workspace-looking type arguments of a generic instantiation type
    /// (`queue.Intrusive(Completion)` -> `["Completion"]`), unwrapping pointers/slices.
    fn generic_type_args(&self, node: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.pointer_type
            || kind == ks.nullable_type
            || kind == ks.slice_type
            || kind == ks.array_type
        {
            return last_type_child(node)
                .map_or_else(Vec::new, |inner| self.generic_type_args(inner));
        }
        if kind == ks.error_union_type {
            let fs = fields();
            let (ok_node, err_node) = two_fields(node, fs.ok, fs.error);
            let mut args = ok_node.map_or_else(Vec::new, |inner| self.generic_type_args(inner));
            if let Some(error_set) = err_node {
                let err_kind = error_set.kind_id();
                if err_kind == ks.identifier || err_kind == ks.field_expression {
                    let error_type = self.type_text(error_set);
                    if is_workspace_type_text(&error_type) {
                        args.push(error_type);
                    }
                }
            }
            return args;
        }
        if kind == ks.call_expression {
            let mut args = Vec::new();
            for_each_call_arg(node, |arg| {
                let text = self.type_text(arg);
                if is_workspace_type_text(&text) {
                    args.push(text);
                }
            });
            return args;
        }
        Vec::new()
    }

    /// Lowers a `test "name" { ... }` block as a test callable.
    fn lower_test(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let mut label_node = None;
        let mut body_node = None;
        for_each_named_child(node, |child| {
            let kid = child.kind_id();
            if label_node.is_none() && (kid == ks.string || kid == ks.identifier) {
                label_node = Some(child);
            } else if body_node.is_none() && kid == ks.block {
                body_node = Some(child);
            } else {
                // Comment or other child.
            }
        });
        let label = label_node.map_or("", |label| self.text(label).trim_matches('"'));
        let idx = self.hir.callables.len();
        self.hir.callables.push(
            Callable::new(
                format!("test {label}"),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                node.span(),
            )
            .with_test(true),
        );
        let saved_type_fn = self.type_fn.take();
        if let Some(body) = body_node {
            self.walk(body, idx, body.span());
        }
        self.type_fn = saved_type_fn;
    }

    // ---------------------------------------------------------------------------------
    // Functions
    // ---------------------------------------------------------------------------------

    /// Lowers a function declaration owned by `owner` (if any), returning its name.
    fn lower_fn(&mut self, node: AstNode<'_>, owner: Option<&str>) -> Option<String> {
        let parts = fn_parts(node);
        let name = self.text(parts.name?).to_owned();
        let return_type = parts
            .return_type
            .map_or_else(String::new, |ret| self.type_text(ret));
        let is_type_fn = return_type == "type";

        let LoweredFnParams {
            frame,
            params,
            type_params,
            value_params,
        } = self.collect_fn_params(parts.parameters);

        let return_types = if return_type.is_empty()
            || matches!(return_type.as_str(), "void" | "noreturn" | "type")
        {
            Vec::new()
        } else {
            vec![self.module_chain_type_alias(return_type, node.span())]
        };
        let kind = if owner.is_some() {
            CallableKind::Method
        } else {
            CallableKind::Function
        };
        let is_static = owner.is_some_and(|owner_name| {
            params
                .first()
                .is_none_or(|first| !self.names_owner(&first.type_name, owner_name))
        });
        // `export fn` is reachable from C, so it is as public as `pub fn`.
        let visibility = if parts.is_public {
            Visibility::Public
        } else {
            Visibility::File
        };
        let fn_span = node.span();
        let idx = self.hir.callables.len();
        self.hir.callables.push(
            Callable::new(
                name.clone(),
                kind,
                owner.map(str::to_owned),
                type_params.clone(),
                params,
                return_types,
                fn_span,
            )
            .with_visibility(visibility)
            .with_static(is_static),
        );

        // Comptime value parameters of a `type`-returning function are captured by every
        // method of the returned container, so scope them to `fn_span` without restricting
        // to `Some(idx)`.
        let param_owner = (!is_type_fn).then_some(idx);
        for (param_name, param_type, span) in value_params {
            let resolved_type = self.module_chain_type_alias(param_type, span);
            if let Some(source) = self.explicit_binding_source(resolved_type) {
                self.hir.bindings.push(Binding::new(
                    param_name,
                    source,
                    param_owner,
                    fn_span,
                    span,
                ));
            }
        }

        self.push_frame(frame);
        if let Some(param_list) = parts.parameters {
            let param_kind = kinds().parameter;
            let type_field = fields().type_;
            for_each_named_child(param_list, |param| {
                if param.kind_id() == param_kind
                    && let Some(ty) = param.child_by_field_id(type_field)
                {
                    self.walk(ty, idx, fn_span);
                }
            });
        }
        if let Some(ret) = parts.return_type {
            self.walk(ret, idx, fn_span);
        }
        let Some(body) = parts.body else {
            self.pop_frame();
            return Some(name);
        };
        let saved_type_fn = self.type_fn.take();
        if is_type_fn {
            self.type_fn = Some(TypeFn {
                name: name.clone(),
                returned: self.returned_ident(body),
                type_params,
            });
        }
        self.walk(body, idx, body.span());
        self.type_fn = saved_type_fn;
        self.pop_frame();
        Some(name)
    }

    /// Lowers the parameter list of a function declaration into its lexical frame, HIR
    /// parameter list, comptime type parameter names, and typed value-parameter bindings.
    fn collect_fn_params(&self, parameters: Option<AstNode<'_>>) -> LoweredFnParams {
        let mut frame = BTreeMap::new();
        let mut params = Vec::new();
        let mut type_params = Vec::new();
        let mut value_params = Vec::new();
        if let Some(param_list) = parameters {
            let param_kind = kinds().parameter;
            let fs = fields();
            for_each_named_child(param_list, |param| {
                if param.kind_id() != param_kind {
                    return;
                }
                let (Some(param_name_node), param_type_node) = two_fields(param, fs.name, fs.type_)
                else {
                    return;
                };
                let param_name = self.text(param_name_node);
                let param_type = param_type_node.map_or_else(String::new, |ty| self.type_text(ty));
                if param_type == "type" || param_type == "anytype" {
                    if param_type == "type" {
                        type_params.push(param_name.to_owned());
                    }
                    let _previous =
                        frame.insert(param_name.to_owned(), Path::Param(param_name.to_owned()));
                } else {
                    let _previous =
                        frame.insert(param_name.to_owned(), Path::Raw(param_name.to_owned()));
                    if !param_type.is_empty() {
                        value_params.push((
                            param_name.to_owned(),
                            param_type.clone(),
                            param.span(),
                        ));
                    }
                }
                params.push(Param::new(Some(param_name.to_owned()), param_type));
            });
        }
        LoweredFnParams {
            frame,
            params,
            type_params,
            value_params,
        }
    }

    /// Returns `true` if a parameter type names the method's own container (`*Self`,
    /// `*const Loop`, `@This()`), i.e. the method takes a receiver. `anytype` counts too,
    /// since it may be called with one.
    fn names_owner(&self, param_type: &str, owner: &str) -> bool {
        let base = param_type
            .trim_start_matches(['*', '?'])
            .trim_start_matches("const ")
            .trim();
        base == owner
            || matches!(base, "anytype" | "@This()" | "Self")
            || matches!(self.lookup(base), Path::Type(target) if target == owner)
    }

    /// Returns the identifier a type function's body returns (`return Self;`), if any.
    fn returned_ident(&self, body: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let mut found = None;
        for_each_named_child(body, |stmt| {
            if found.is_some() {
                return;
            }
            let kid = stmt.kind_id();
            let ret = if kid == ks.return_expression {
                Some(stmt)
            } else if kid == ks.expression_statement {
                find_named_child(stmt, |child| child.kind_id() == ks.return_expression)
            } else {
                None
            };
            if let Some(ret_node) = ret
                && let Some(value) = first_named_child(ret_node)
                && value.kind_id() == ks.identifier
            {
                found = Some(self.text(value).to_owned());
            }
        });
        found
    }

    // ---------------------------------------------------------------------------------
    // Bodies
    // ---------------------------------------------------------------------------------

    /// Walks a function-body subtree, collecting bindings and call sites for `caller`.
    fn walk(&mut self, node: AstNode<'_>, caller: usize, scope: Span) {
        if kinds().is_walk_leaf(node.kind_id()) {
            return;
        }
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor, caller, scope);
    }

    /// Walks the subtree currently focused by `cursor` without allocating intermediate
    /// cursors or child `Vec`s.
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>, caller: usize, scope: Span) {
        let node = AstNode::new(cursor.node());
        let kind = node.kind_id();
        let ks = kinds();
        if ks.is_walk_leaf(kind) {
            return;
        }
        if kind == ks.block {
            self.push_frame(BTreeMap::new());
            let block_scope = node.span();
            for_each_named_child_cursor(cursor, |child| {
                self.walk_cursor(child, caller, block_scope);
            });
            self.pop_frame();
        } else if kind == ks.variable_declaration {
            self.lower_local_decl(node, caller, scope);
        } else if kind == ks.call_expression {
            self.lower_call(node, caller, scope);
        } else if kind == ks.builtin_function {
            if self.builtin_name(node) != "@import" {
                for_each_builtin_arg(node, |arg| self.walk(arg, caller, scope));
            }
        } else if kind == ks.return_expression {
            self.lower_return(node, caller, scope);
        } else if kind == ks.for_statement || kind == ks.for_expression {
            self.walk_with_payloads(node, caller, PayloadKind::For);
        } else if kind == ks.while_statement
            || kind == ks.while_expression
            || kind == ks.if_statement
            || kind == ks.if_expression
        {
            self.walk_with_payloads(node, caller, PayloadKind::Cond);
        } else if kind == ks.catch_expression || kind == ks.else_clause {
            self.walk_with_payloads(node, caller, PayloadKind::Plain);
        } else if kind == ks.switch_case {
            self.walk_with_payloads(node, caller, PayloadKind::Switch);
        } else if kind == ks.function_declaration || kind == ks.test_declaration {
            // Nested functions and tests are not lowered as part of the enclosing caller.
        } else if ks.is_container_kind(kind) {
            self.lower_anonymous_container(node, caller);
        } else {
            for_each_named_child_cursor(cursor, |child| self.walk_cursor(child, caller, scope));
        }
    }

    /// Lowers `return struct {...};` or `return OtherType(...);` inside a type function as
    /// the returned named type (or type alias).
    fn lower_return(&mut self, node: AstNode<'_>, caller: usize, scope: Span) {
        if let Some(type_fn) = self.type_fn.clone()
            && let Some(value) = first_named_child(node)
        {
            if kinds().is_container_kind(value.kind_id()) {
                self.lower_container(
                    value,
                    Some(&type_fn.name),
                    type_fn.type_params,
                    Some(caller),
                );
                return;
            }
            if type_fn.returned.is_none() {
                let qualified = self
                    .qualified_container_name(Some(&type_fn.name))
                    .unwrap_or_else(|| type_fn.name.clone());
                if value.kind_id() == kinds().switch_expression {
                    let arms = self.switch_arm_types(value);
                    if let Some(alias) = Self::lower_type_switch(node, arms, qualified) {
                        self.hir.types.push(alias);
                    }
                } else {
                    let target = self.type_text(value);
                    if !target.is_empty()
                        && target != type_fn.name
                        && target != qualified
                        && !matches!(target.as_str(), "void" | "noreturn" | "type")
                    {
                        self.hir.types.push(TypeDecl::new(
                            qualified,
                            TypeKind::Alias,
                            type_fn.type_params,
                            Vec::new(),
                            Vec::new(),
                            Some(target),
                            node.span(),
                        ));
                    }
                }
            }
        }
        for_each_named_child(node, |child| self.walk(child, caller, scope));
    }

    /// Lowers an anonymous container used as an expression (`(struct { fn cb() ... }).cb`):
    /// its functions are lowered as standalone callables so their own calls are attributed
    /// to them.
    fn lower_anonymous_container(&mut self, node: AstNode<'_>, _caller: usize) {
        let ks = kinds();
        self.containers.push(None);
        self.push_frame(BTreeMap::new());
        self.prescan_decls(node);
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.function_declaration {
                let _name = self.lower_fn(child, None);
            }
        });
        self.pop_frame();
        let _container = self.containers.pop();
    }

    /// Lowers a local `const`/`var` declaration into a binding and a symbol.
    fn lower_local_decl(&mut self, node: AstNode<'_>, caller: usize, scope: Span) {
        // Assignments (`a.b = f();`, `x = y;`) parse as declarations without `const`/`var`.
        let parts = var_decl_parts(node);
        let Some(name_node) = parts.name.filter(|_name| parts.is_decl) else {
            for_each_named_child(node, |child| self.walk(child, caller, scope));
            return;
        };
        let name = self.text(name_node).to_owned();
        let value = parts.value;

        if let Some(container) = value.filter(|val| kinds().is_container_kind(val.kind_id())) {
            let (type_name, type_params) = match self.type_fn.clone() {
                Some(type_fn) if type_fn.returned.as_deref() == Some(name.as_str()) => {
                    (type_fn.name, type_fn.type_params)
                }
                Some(_) | None => (name.clone(), Vec::new()),
            };
            let qualified = self
                .qualified_container_name(Some(&type_name))
                .unwrap_or_else(|| type_name.clone());
            self.insert_symbol(name, Path::Type(qualified));
            self.lower_container(container, Some(&type_name), type_params, Some(caller));
            return;
        }

        let path = value.map_or_else(
            || Path::Raw(name.clone()),
            |val| self.local_decl_path(parts.is_pub, &name, val),
        );
        if matches!(path, Path::Raw(_)) {
            let source = match (parts.ty, value) {
                (Some(type_node), _) => self.explicit_binding_source(self.type_text(type_node)),
                (None, Some(val)) => self.value_source(val),
                (None, None) => None,
            };
            if let Some(binding_source) = source {
                self.hir.bindings.push(Binding::new(
                    name.clone(),
                    binding_source,
                    Some(caller),
                    scope,
                    node.span(),
                ));
            }
        }
        if let Some(ty) = parts.ty {
            self.walk(ty, caller, scope);
        }
        if let Some(val) = value {
            self.walk(val, caller, scope);
        }
        self.insert_symbol(name, path);
    }

    /// Classifies the value of a local `const`/`var` declaration inside a function body.
    ///
    /// Unlike container-level [`Self::decl_path`], a local instantiation of a type function
    /// (`const P = Part(Action);`) does not emit a [`TypeDecl`] named `P`, so `P` binds
    /// directly to the instantiated type (`Part`) rather than to itself. Typed allocator
    /// calls (`try aa.alloc(Worker(F), n)`) always produce a runtime value, even when `aa`
    /// came from a `std` allocator.
    fn local_decl_path(&mut self, is_public: bool, name: &str, value: AstNode<'_>) -> Path {
        if self.is_local_type_instance(value)
            && let Some(function) = value.child_by_field_id(fields().function)
        {
            return Path::Type(self.text(function).to_owned());
        }
        let inner = self.unwrap_value_wrappers(value);
        if inner.kind_id() == kinds().call_expression && self.allocator_call_source(inner).is_some()
        {
            return Path::Raw(name.to_owned());
        }
        self.decl_path(is_public, name, value)
    }

    /// Strips value-preserving expression wrappers (`try`, `catch`, `orelse`, parens, etc.).
    fn unwrap_value_wrappers<'tree>(&self, node: AstNode<'tree>) -> AstNode<'tree> {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.try_expression
            || kind == ks.parenthesized_expression
            || kind == ks.comptime_expression
            || kind == ks.nosuspend_expression
            || kind == ks.catch_expression
            || kind == ks.unary_expression
        {
            return first_named_child(node).map_or(node, |inner| self.unwrap_value_wrappers(inner));
        }
        if kind == ks.binary_expression {
            let fs = fields();
            let (op, left) = two_fields(node, fs.operator, fs.left);
            if op.is_some_and(|op_node| self.text(op_node) == "orelse") {
                return left.map_or(node, |left_node| self.unwrap_value_wrappers(left_node));
            }
        }
        node
    }

    /// Binds `name` to `path` in the innermost frame.
    fn insert_symbol(&mut self, name: String, path: Path) {
        if let Some(frame) = self.frames.last_mut() {
            let _previous = frame.insert(name, path);
        }
    }

    /// Walks a control-flow node that may capture payloads (`|x|`), binding them first.
    fn walk_with_payloads(&mut self, node: AstNode<'_>, caller: usize, kind: PayloadKind) {
        let ks = kinds();
        let scope = node.span();
        let Some(payload) = find_named_child(node, |child| child.kind_id() == ks.payload) else {
            for_each_named_child(node, |child| self.walk(child, caller, scope));
            return;
        };
        let sources: Vec<Option<BindingSource>> = match kind {
            PayloadKind::For => {
                let mut iterables = Vec::new();
                let mut seen_payload = false;
                for_each_named_child(node, |child| {
                    if seen_payload {
                        return;
                    }
                    if child.kind_id() == ks.payload {
                        seen_payload = true;
                    } else if let Some(enum_ty) = self.enum_values_iterable_type(child) {
                        iterables.push(Some(BindingSource::ExplicitType { type_name: enum_ty }));
                    } else {
                        iterables.push(
                            self.iterable_text(child)
                                .map(|collection| BindingSource::CollectionElem { collection }),
                        );
                    }
                });
                iterables
            }
            PayloadKind::Cond => vec![
                node.child_by_field_id(fields().condition)
                    .and_then(|cond| self.value_text(cond))
                    .map(|target| BindingSource::Alias { target }),
            ],
            PayloadKind::Switch => vec![self.switch_case_binding_source(node)],
            PayloadKind::Plain => Vec::new(),
        };

        self.push_frame(BTreeMap::new());
        let mut pos = 0_usize;
        for_each_named_child(payload, |name_node| {
            if name_node.kind_id() != ks.identifier {
                return;
            }
            let name = self.text(name_node).to_owned();
            let source = sources.get(pos).cloned().flatten();
            pos = pos.saturating_add(1);
            if let Some(binding_source) = source {
                self.hir.bindings.push(Binding::new(
                    name.clone(),
                    binding_source,
                    Some(caller),
                    scope,
                    name_node.span(),
                ));
            }
            self.insert_symbol(name.clone(), Path::Raw(name));
        });
        for_each_named_child(node, |child| {
            if child != payload {
                self.walk(child, caller, scope);
            }
        });
        self.pop_frame();
    }

    /// Derives a binding source for a `switch` prong payload:
    /// - `.tag => |val|` on a tagged union binds `val` to `{scrutinee}.{tag}`.
    /// - `inline else => |val|` or `inline .a, .b => |val|` binds `val` as an alias of
    ///   `{scrutinee}` (for comptime enum/tag specialization).
    fn switch_case_binding_source(&self, node: AstNode<'_>) -> Option<BindingSource> {
        let scrutinee = switch_scrutinee(node)?;
        let expr = self.value_text(scrutinee)?;
        if let Some(tag) = self.single_switch_tag(node) {
            return Some(BindingSource::FieldAccess {
                expr: format!("{expr}.{tag}"),
            });
        }
        if self.is_inline_switch_case(node) {
            return Some(BindingSource::Alias { target: expr });
        }
        None
    }

    /// Returns `true` if `switch_case` begins with the `inline` keyword (`inline else => |x|`,
    /// `inline .a, .b => |x|`).
    fn is_inline_switch_case(&self, node: AstNode<'_>) -> bool {
        let arrow = kinds().arrow_tok;
        let mut found = false;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let child = AstNode::new(cursor.node());
                if child.kind_id() == arrow {
                    break;
                }
                if !child.is_named() && self.text(child) == "inline" {
                    found = true;
                    break;
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        found
    }

    /// Returns the tag name if `switch_case` matches a single `.tag` enum literal before `=>`.
    fn single_switch_tag(&self, node: AstNode<'_>) -> Option<&'src str> {
        let ks = kinds();
        let mut case_expr: Option<AstNode<'_>> = None;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let child = AstNode::new(cursor.node());
                let kid = child.kind_id();
                if kid == ks.arrow_tok {
                    break;
                }
                if kid == ks.else_kw || kid == ks.ellipsis_tok {
                    return None;
                }
                if child.is_named() && kid != ks.comment {
                    if case_expr.is_some() {
                        return None;
                    }
                    case_expr = Some(child);
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        let tag_node = case_expr?;
        if tag_node.kind_id() != ks.field_expression {
            return None;
        }
        let fs = fields();
        let (object, member) = two_fields(tag_node, fs.object, fs.member);
        if object.is_some() {
            return None;
        }
        member.map(|node_member| self.text(node_member))
    }

    /// Recognizes `std.enums.values(EnumType)` as a `for`-loop iterable whose elements have
    /// type `EnumType`.
    fn enum_values_iterable_type(&mut self, node: AstNode<'_>) -> Option<String> {
        let inner = self.unwrap_value_wrappers(node);
        if inner.kind_id() != kinds().call_expression {
            return None;
        }
        let fs = fields();
        let function = Self::unwrap_negated_callee(inner.child_by_field_id(fs.function)?);
        if function.kind_id() != kinds().field_expression
            || self.field_text(function, fs.member) != Some("values")
        {
            return None;
        }
        let mut first_arg = None;
        let mut arg_count = 0_usize;
        for_each_call_arg(inner, |arg| {
            if first_arg.is_none() {
                first_arg = Some(arg);
            }
            arg_count = arg_count.saturating_add(1);
        });
        let arg0 = first_arg.filter(|_| arg_count == 1)?;
        if !self.is_type_arg(arg0) {
            return None;
        }
        let raw = self.type_text(arg0);
        if raw.is_empty() {
            return None;
        }
        Some(self.module_chain_type_alias(raw, inner.span()))
    }

    /// Returns the core-friendly text of a `for` iterable, or `None` for ranges.
    fn iterable_text(&self, node: AstNode<'_>) -> Option<String> {
        if node.kind_id() == kinds().range_expression {
            return None;
        }
        self.value_text(node)
    }

    /// Returns the core-friendly text of a runtime value expression.
    fn value_text(&self, node: AstNode<'_>) -> Option<String> {
        match self.resolve(node) {
            Path::Raw(text) | Path::FnAlias(text) => Some(text),
            Path::Member(owner, member) => Some(format!("{owner}.{member}")),
            Path::Std(_)
            | Path::Dep(_)
            | Path::Type(_)
            | Path::Module(_)
            | Path::Param(_)
            | Path::Unknown => None,
        }
    }

    /// Derives a binding source from an initializer expression.
    fn value_source(&mut self, node: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.try_expression
            || kind == ks.parenthesized_expression
            || kind == ks.comptime_expression
            || kind == ks.nosuspend_expression
            || kind == ks.catch_expression
            || kind == ks.unary_expression
        {
            let inner = first_named_child(node)?;
            return self.value_source(inner);
        }
        if kind == ks.binary_expression {
            let fs = fields();
            let (op, left) = two_fields(node, fs.operator, fs.left);
            if op.is_none_or(|op_node| self.text(op_node) != "orelse") {
                return None;
            }
            return self.value_source(left?);
        }
        if kind == ks.struct_initializer {
            let ty = first_named_child(node)?;
            return explicit(self.type_text(ty));
        }
        if kind == ks.builtin_function {
            if self.builtin_name(node) != "@as" {
                return None;
            }
            let ty = first_builtin_arg(node)?;
            return explicit(self.type_text(ty));
        }
        if kind == ks.call_expression {
            if let Some(alloc_source) = self.allocator_call_source(node) {
                return Some(alloc_source);
            }
            return match self.resolve(node) {
                Path::Raw(expr) if expr.ends_with(')') => Some(BindingSource::CallReturn {
                    expr,
                    return_index: 0,
                }),
                Path::Std(path) | Path::Dep(path) => explicit(path),
                Path::Raw(_)
                | Path::Type(_)
                | Path::Member(_, _)
                | Path::Module(_)
                | Path::Param(_)
                | Path::FnAlias(_)
                | Path::Unknown => None,
            };
        }
        if kind == ks.identifier
            || kind == ks.field_expression
            || kind == ks.index_expression
            || kind == ks.null_coercion_expression
            || kind == ks.dereference_expression
        {
            return match self.resolve(node) {
                Path::Raw(target) if kind == ks.identifier => Some(BindingSource::Alias { target }),
                Path::Raw(expr) => Some(BindingSource::FieldAccess { expr }),
                Path::Member(owner, member) => Some(BindingSource::FieldAccess {
                    expr: format!("{owner}.{member}"),
                }),
                Path::FnAlias(target) => Some(BindingSource::FunctionValue { target }),
                Path::Std(path) | Path::Dep(path) => explicit(path),
                Path::Type(_) | Path::Module(_) | Path::Param(_) | Path::Unknown => None,
            };
        }
        if kind == ks.if_expression || kind == ks.if_statement {
            return self.if_value_source(node);
        }
        if kind == ks.block || kind == ks.block_expression {
            return self.block_value_source(node);
        }
        if kind == ks.labeled_statement || kind == ks.labeled_type_expression {
            let block = find_named_child(node, |child| {
                let child_kind = child.kind_id();
                child_kind == ks.block || child_kind == ks.block_expression
            })?;
            return self.block_value_source(block);
        }
        None
    }

    /// Derives a binding source from a value-producing `if` expression by combining its
    /// `then` and `else` branches.
    fn if_value_source(&mut self, node: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let cond_field = fields().condition;
        let mut sources = Vec::new();
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                let fid = cursor.field_id().map_or(0, NonZeroU16::get);
                if raw.is_named() && fid != cond_field {
                    let child = AstNode::new(raw);
                    let kid = child.kind_id();
                    if kid == ks.else_clause {
                        if let Some(else_val) = last_named_child(child)
                            && let Some(src) = self.value_source(else_val)
                        {
                            sources.push(src);
                        }
                    } else if kid != ks.payload
                        && kid != ks.comment
                        && let Some(src) = self.value_source(child)
                    {
                        sources.push(src);
                    } else {
                        // Payload or comment.
                    }
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        match sources.len() {
            0 => None,
            1 => sources.into_iter().next(),
            _ => {
                let mut iter = sources.into_iter();
                let first = iter.next()?;
                let second = iter.next()?;
                if let BindingSource::ExplicitType { type_name } = first {
                    Some(BindingSource::OrFallback {
                        declared: Some(type_name),
                        fallback: Box::new(second),
                    })
                } else {
                    Some(first)
                }
            }
        }
    }

    /// Derives a binding source from a block expression (`blk: { const h = x.y; break :blk h; }`)
    /// by inspecting its `break` value (resolving a local declared inside the same block).
    fn block_value_source(&mut self, block: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let mut last_break = None;
        for_each_named_child(block, |stmt| {
            if stmt.kind_id() == ks.break_expression {
                last_break = Some(stmt);
            } else if let Some(found) =
                find_named_child(stmt, |child| child.kind_id() == ks.break_expression)
            {
                last_break = Some(found);
            } else {
                // Not a break statement.
            }
        });
        let break_expr = last_break?;
        let mut last_val = None;
        for_each_named_child(break_expr, |child| {
            let kid = child.kind_id();
            if kid != ks.break_label && kid != ks.comment {
                last_val = Some(child);
            }
        });
        let val = last_val?;
        if val.kind_id() == ks.identifier {
            let ident = self.text(val);
            let mut cursor = block.walk();
            if cursor.goto_first_child() {
                loop {
                    let stmt = AstNode::new(cursor.node());
                    if stmt.is_named() {
                        let decl_node = if stmt.kind_id() == ks.variable_declaration {
                            Some(stmt)
                        } else {
                            find_named_child(stmt, |child| {
                                child.kind_id() == ks.variable_declaration
                            })
                        };
                        if let Some(decl_stmt) = decl_node {
                            let parts = var_decl_parts(decl_stmt);
                            if parts.is_decl
                                && parts
                                    .name
                                    .is_some_and(|name_node| self.text(name_node) == ident)
                            {
                                if let Some(type_node) = parts.ty {
                                    return explicit(self.type_text(type_node));
                                }
                                let init = parts.value?;
                                return self.value_source(init);
                            }
                        }
                    }
                    if !cursor.goto_next_sibling() {
                        break;
                    }
                }
            }
        }
        self.value_source(val)
    }

    /// Recognizes Zig typed allocator calls (`alloc.create(T)`, `alloc.alloc(T, n)`,
    /// `alloc.dupe(T, slice)`) and typed cast calls (`val.as(T)`) when the first argument
    /// is a type expression.
    fn allocator_call_source(&mut self, node: AstNode<'_>) -> Option<BindingSource> {
        let fs = fields();
        let raw_function = node.child_by_field_id(fs.function)?;
        let function = Self::unwrap_negated_callee(raw_function);
        if function.kind_id() != kinds().field_expression {
            return None;
        }
        let method = self.field_text(function, fs.member)?;
        let mut first_arg = None;
        let mut arg_count = 0_usize;
        for_each_call_arg(node, |arg| {
            if first_arg.is_none() {
                first_arg = Some(arg);
            }
            arg_count = arg_count.saturating_add(1);
        });
        let arg0 = first_arg?;
        let is_slice = match method {
            "create" if matches!(arg_count, 1 | 2) => false,
            "as" if arg_count == 1 => false,
            "bytesAsValue" if arg_count == 2 => false,
            "alloc" | "dupe" | "bytesAsSlice" if arg_count == 2 => true,
            _ => return None,
        };
        if !self.is_type_arg(arg0) {
            return None;
        }
        let raw_elem = self.type_text(arg0);
        if raw_elem.is_empty() {
            return None;
        }
        let elem = self.module_chain_type_alias(raw_elem, node.span());
        let type_name = if is_slice { format!("[]{elem}") } else { elem };
        explicit(type_name)
    }

    /// Returns `true` if `node` looks like a Zig type expression passed as a comptime
    /// argument (e.g. `u8`, `Conn`, `*Item`, `mod.Session`, `std.ArrayList(u8)`).
    fn is_type_arg(&self, node: AstNode<'_>) -> bool {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.builtin_type
            || kind == ks.pointer_type
            || kind == ks.nullable_type
            || kind == ks.slice_type
            || kind == ks.array_type
            || kind == ks.error_union_type
            || kind == ks.function_signature
            || kind == ks.comptime_type_expression
        {
            return true;
        }
        if kind == ks.parenthesized_expression {
            return last_named_child(node).is_some_and(|inner| self.is_type_arg(inner));
        }
        if kind == ks.identifier {
            let text = self.text(node);
            return is_type_name(text)
                || matches!(self.lookup(text), Path::Type(_) | Path::Param(_));
        }
        if kind == ks.field_expression {
            return match self.resolve(node) {
                Path::Type(_) => true,
                Path::Std(path) | Path::Dep(path) => is_type_name(normalize_tail(&path)),
                Path::Member(_, _)
                | Path::Module(_)
                | Path::Param(_)
                | Path::FnAlias(_)
                | Path::Raw(_)
                | Path::Unknown => false,
            };
        }
        if kind == ks.call_expression {
            if self.is_local_type_instance(node) {
                return true;
            }
            return match self.resolve(node) {
                Path::Type(_) => true,
                Path::Std(path) | Path::Dep(path) => is_type_name(normalize_tail(&path)),
                Path::Member(_, _)
                | Path::Module(_)
                | Path::Param(_)
                | Path::FnAlias(_)
                | Path::Raw(_)
                | Path::Unknown => false,
            };
        }
        false
    }

    // ---------------------------------------------------------------------------------
    // Calls
    // ---------------------------------------------------------------------------------

    /// Emits the call site for `node` and walks its callee object and arguments.
    fn lower_call(&mut self, node: AstNode<'_>, caller: usize, scope: Span) {
        let fs = fields();
        let Some(raw_function) = node.child_by_field_id(fs.function) else {
            return;
        };
        self.walk_callee_prefix_errors(raw_function, caller, scope);
        let function = Self::unwrap_negated_callee(raw_function);
        self.emit_call(node, function, caller);
        let ks = kinds();
        let fn_kind = function.kind_id();
        if fn_kind == ks.identifier {
            // Bare identifier callee has no nested subexpressions.
        } else if fn_kind == ks.field_expression {
            if let Some(object) = function.child_by_field_id(fs.object) {
                self.walk(object, caller, scope);
            }
        } else {
            self.walk(function, caller, scope);
        }
        for_each_call_arg(node, |arg| self.walk(arg, caller, scope));
    }

    /// Walks any error-set expression in a callee prefix (`ParseError(S)!Parsed(T)`).
    fn walk_callee_prefix_errors(&mut self, node: AstNode<'_>, caller: usize, scope: Span) {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.error_union_type {
            let fs = fields();
            let (err_node, ok_node) = two_fields(node, fs.error, fs.ok);
            if let Some(err) = err_node {
                self.walk(err, caller, scope);
            }
            if let Some(ok) = ok_node {
                self.walk_callee_prefix_errors(ok, caller, scope);
            }
        } else if kind == ks.nullable_type
            || kind == ks.pointer_type
            || kind == ks.slice_type
            || kind == ks.array_type
        {
            if let Some(inner) = last_type_child(node) {
                self.walk_callee_prefix_errors(inner, caller, scope);
            }
        } else {
            // Leaf callee expression.
        }
    }

    /// Unwraps leading type/negation prefixes that `tree-sitter-zig` attaches to the callee
    /// of a `call_expression` (`!isValid(...)`, `Err!Foo(...)`, `?Bar(...)`, `[]const Baz(...)`).
    fn unwrap_negated_callee(node: AstNode<'_>) -> AstNode<'_> {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.error_union_type {
            if let Some(inner) = node.child_by_field_id(fields().ok) {
                return Self::unwrap_negated_callee(inner);
            }
        } else if kind == ks.nullable_type
            || kind == ks.pointer_type
            || kind == ks.slice_type
            || kind == ks.array_type
        {
            if let Some(inner) = last_type_child(node) {
                return Self::unwrap_negated_callee(inner);
            }
        } else {
            // Callee is not wrapped in a type prefix.
        }
        node
    }

    /// Emits a [`CallSite`] for a call whose callee expression is `function`.
    fn emit_call(&mut self, node: AstNode<'_>, function: AstNode<'_>, caller: usize) {
        let callee_node = Self::unwrap_negated_callee(function);
        let ks = kinds();
        let kind = callee_node.kind_id();
        let target = if kind == ks.identifier {
            self.ident_call_target(callee_node, caller)
        } else if kind == ks.field_expression {
            self.member_call_target(callee_node)
        } else {
            None
        };
        let Some((callee_name, qualifier)) = target else {
            return;
        };
        let callback_args = self.callback_args(node);
        self.hir.calls.push(
            CallSite::new(
                callee_name,
                qualifier,
                Vec::new(),
                Some(caller),
                node.span(),
            )
            .with_callback_args(callback_args),
        );
    }

    /// Resolves a bare-identifier callee (`foo()`, an alias of `std.debug.assert`, ...).
    fn ident_call_target(
        &mut self,
        function: AstNode<'_>,
        caller: usize,
    ) -> Option<(String, Option<String>)> {
        let name = self.text(function).to_owned();
        if let Some((target, member)) = self.lookup_member_import(&name) {
            // `run()` / `ThreadPool(F)` after `const run = @import("a.zig").run;` calls that
            // file's free function or file-as-struct static method (Zig forbids locals
            // shadowing a container declaration).
            let qualifier = if let Some(stem) = FsPath::new(&target)
                .file_stem()
                .and_then(|stem| stem.to_str())
                .filter(|stem| is_type_name(stem))
            {
                self.sym_import_alias(&target, stem, self.file_span)
            } else {
                self.file_import_alias(&target, self.file_span)
            };
            return Some((member, Some(qualifier)));
        }
        match self.lookup(&name) {
            Path::Std(path) | Path::Dep(path) => {
                let (qualifier, target_name) = path.rsplit_once('.')?;
                Some((target_name.to_owned(), Some(qualifier.to_owned())))
            }
            Path::Type(type_name) => Some((type_name, None)),
            Path::FnAlias(target) => Some((target, None)),
            // A function of the caller's own container stays a bare (implicit-self) call.
            // When `caller` is an enclosing type function (whose `owner_type` is `None`),
            // keep the container qualifier so the call resolves to the returned struct's method.
            Path::Member(owner, member)
                if self.containers.last().and_then(Option::as_deref) == Some(owner.as_str())
                    && self
                        .hir
                        .callables
                        .get(caller)
                        .and_then(|cb| cb.owner_type.as_deref())
                        == Some(owner.as_str()) =>
            {
                Some((member, None))
            }
            Path::Member(owner, member) => Some((member, Some(owner))),
            Path::Module(segments) => self.module_call_target(&name, &segments),
            Path::Param(_) | Path::Raw(_) | Path::Unknown => Some((name, None)),
        }
    }

    /// Resolves a `object.member(...)` callee.
    fn member_call_target(&mut self, function: AstNode<'_>) -> Option<(String, Option<String>)> {
        let fs = fields();
        let (Some(object), Some(member_node)) = two_fields(function, fs.object, fs.member) else {
            return None;
        };
        let member = self.text(member_node).to_owned();
        if object.kind_id() == kinds().builtin_function && self.builtin_name(object) == "@import" {
            let target = self.import_target(object);
            if has_zig_ext(&target) {
                // `@import("metrics.zig").write(w)` calls `write` of that file.
                return Some((member, Some(self.file_import_alias(&target, object.span()))));
            }
        }
        let resolved_object = {
            let unwrapped = self.unwrap_value_wrappers(object);
            if unwrapped.kind_id() == kinds().struct_initializer {
                first_named_child(unwrapped).map_or(Path::Unknown, |ty| self.resolve(ty))
            } else {
                self.resolve(object)
            }
        };
        let qualifier = match resolved_object {
            Path::Std(path)
            | Path::Dep(path)
            | Path::Type(path)
            | Path::Raw(path)
            | Path::FnAlias(path) => path,
            Path::Param(name) => name,
            Path::Member(owner, field) => format!("{owner}.{field}"),
            Path::Module(segments) => {
                if segments
                    .first()
                    .is_some_and(|root| self.file_aliases.contains(root))
                {
                    segments.join(".")
                } else if let Some(last) = segments.last() {
                    last.clone()
                } else {
                    let display: String = self
                        .text(function)
                        .chars()
                        .filter(|ch| !ch.is_whitespace())
                        .collect();
                    return self.module_call_target(&display, &[member]);
                }
            }
            Path::Unknown => "<expr>".to_owned(),
        };
        Some((member, Some(qualifier)))
    }

    /// Targets a call through an opaque module: `module.fn()` becomes a function-value call
    /// of `fn` (resolved by the core as a free function, never as a method of the caller's
    /// own type); `module.ns.fn()` becomes a call qualified by the namespace `ns` (or the
    /// full dotted module chain when rooted at a relative file import).
    fn module_call_target(
        &mut self,
        display: &str,
        segments: &[String],
    ) -> Option<(String, Option<String>)> {
        match segments {
            [] => None,
            [target] => {
                if self.fn_value_bindings.insert(display.to_owned()) {
                    self.hir.bindings.push(Binding::new(
                        display.to_owned(),
                        BindingSource::FunctionValue {
                            target: target.clone(),
                        },
                        None,
                        self.file_span,
                        self.file_span,
                    ));
                }
                Some((display.to_owned(), None))
            }
            [prefix @ .., callee]
                if prefix
                    .first()
                    .is_some_and(|root| self.file_aliases.contains(root)) =>
            {
                Some((callee.clone(), Some(prefix.join("."))))
            }
            [.., namespace, callee] => Some((callee.clone(), Some(namespace.clone()))),
        }
    }

    /// Returns bare-identifier arguments naming free functions of this file
    /// (`loop.run(ctx, onTimer)`).
    fn callback_args(&self, node: AstNode<'_>) -> Vec<String> {
        let ident_kind = kinds().identifier;
        let mut out = Vec::new();
        for_each_call_arg(node, |arg| {
            if arg.kind_id() == ident_kind {
                let name = self.text(arg);
                if self.file_fns.contains(name)
                    && !self.frames.iter().any(|frame| frame.contains_key(name))
                {
                    out.push(name.to_owned());
                }
            }
        });
        out
    }

    // ---------------------------------------------------------------------------------
    // Path resolution
    // ---------------------------------------------------------------------------------

    /// Looks `name` up through the lexical frames.
    fn lookup(&self, name: &str) -> Path {
        self.frames
            .iter()
            .rev()
            .find_map(|frame| frame.get(name).cloned())
            .unwrap_or_else(|| Path::Raw(name.to_owned()))
    }

    /// Classifies the value of `const name = value;`.
    fn decl_path(&mut self, is_public: bool, name: &str, value: AstNode<'_>) -> Path {
        let ks = kinds();
        let kind = value.kind_id();
        if ks.is_container_kind(kind)
            || (is_type_name(name)
                && (self.is_error_set_merge(value) || !self.switch_arm_types(value).is_empty()))
            || self.is_local_type_instance(value)
        {
            let qualified = self
                .qualified_container_name(Some(name))
                .unwrap_or_else(|| name.to_owned());
            return Path::Type(qualified);
        }
        if kind == ks.builtin_function && self.builtin_name(value) == "@import" {
            return self.import_path(value, Some(name), is_public);
        }
        if let Some(path) = self.member_import(is_public, name, value) {
            return path;
        }
        if let Some(path) = self.resolve_comptime_type_expr(value) {
            return path;
        }
        match self.resolve_mut(value) {
            Path::Raw(_) | Path::Unknown => Path::Raw(name.to_owned()),
            other @ (Path::Std(_)
            | Path::Dep(_)
            | Path::Type(_)
            | Path::Member(_, _)
            | Path::Module(_)
            | Path::Param(_)
            | Path::FnAlias(_)) => other,
        }
    }

    /// Resolves a comptime type-producing `if` or labeled block expression
    /// (`if (cond) RealType else void`, `T: { ... break :T TreeType(...); }`).
    fn resolve_comptime_type_expr(&self, node: AstNode<'_>) -> Option<Path> {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.if_expression || kind == ks.if_statement || kind == ks.if_type_expression {
            let arm = self.if_type_arm_node(node)?;
            let path = self.resolve(arm);
            if matches!(path, Path::Type(_) | Path::Std(_) | Path::Dep(_)) {
                return Some(path);
            }
            return None;
        }
        if kind == ks.block
            || kind == ks.block_expression
            || kind == ks.labeled_statement
            || kind == ks.labeled_type_expression
        {
            let val = block_break_value(node)?;
            let path = self.resolve(val);
            if matches!(path, Path::Type(_) | Path::Std(_) | Path::Dep(_)) {
                return Some(path);
            }
        }
        None
    }

    /// Like [`Self::resolve`], but registers imports for inline `@import` roots.
    fn resolve_mut(&mut self, node: AstNode<'_>) -> Path {
        if let Some(import) = self.inline_import(node) {
            let _path = self.import_path(import, None, false);
        }
        self.resolve(node)
    }

    /// Returns the `@import(...)` builtin at the root of a member chain, if any.
    fn inline_import<'tree>(&self, node: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.builtin_function {
            (self.builtin_name(node) == "@import").then_some(node)
        } else if kind == ks.field_expression {
            self.inline_import(node.child_by_field_id(fs.object)?)
        } else if kind == ks.call_expression {
            self.inline_import(node.child_by_field_id(fs.function)?)
        } else {
            None
        }
    }

    /// Extracts `(target_file, segments)` from a dotted field chain rooted at an inline
    /// relative `@import("file.zig")` (e.g. `@import("pool.zig").Pool.Message`).
    fn inline_import_chain(&self, node: AstNode<'_>) -> Option<(String, Vec<String>)> {
        let ks = kinds();
        let fs = fields();
        let mut segments = Vec::new();
        let mut cur = node;
        while cur.kind_id() == ks.field_expression {
            let (Some(object), Some(member_node)) = two_fields(cur, fs.object, fs.member) else {
                return None;
            };
            segments.push(self.text(member_node).to_owned());
            cur = object;
        }
        if cur.kind_id() == ks.builtin_function && self.builtin_name(cur) == "@import" {
            let target = self.import_target(cur);
            if has_zig_ext(&target) && !segments.is_empty() {
                segments.reverse();
                return Some((target, segments));
            }
        }
        None
    }

    /// Handles `const Name = @import("file.zig").Member;` and `const Name = mod.Member;`
    /// (when `mod` is a relative file import): emits an import binding `Name` to `Member`
    /// of that file, so the core resolves `Name` there instead of by its short name.
    fn member_import(&mut self, is_public: bool, name: &str, value: AstNode<'_>) -> Option<Path> {
        let ks = kinds();
        if value.kind_id() != ks.field_expression {
            return None;
        }
        if let Some((target, segments)) = self.inline_import_chain(value)
            && segments.len() >= 2
            && segments.last().is_some_and(|last| is_type_name(last))
        {
            let qualified_sym = segments.join(".");
            if self.import_aliases.insert(name.to_owned()) {
                self.hir.imports.push(Import::new(
                    target,
                    Some(qualified_sym),
                    Some(name.to_owned()),
                    false,
                    value.span(),
                ));
            }
            let _new = self.file_aliases.insert(name.to_owned());
            return Some(Path::Type(name.to_owned()));
        }
        let fs = fields();
        let (Some(object), Some(member_node)) = two_fields(value, fs.object, fs.member) else {
            return None;
        };
        let obj_kind = object.kind_id();
        let (target, is_indirect) =
            if obj_kind == ks.builtin_function && self.builtin_name(object) == "@import" {
                (self.import_target(object), false)
            } else if obj_kind == ks.identifier {
                let alias = self.text(object);
                if matches!(self.lookup(alias), Path::Module(_) | Path::Type(_)) {
                    (self.file_import_targets.get(alias)?.clone(), true)
                } else {
                    return None;
                }
            } else {
                return None;
            };
        let member = self.text(member_node).to_owned();
        if !has_zig_ext(&target) {
            return None;
        }
        if let Some(frame) = self.member_import_frames.last_mut() {
            let _previous = frame.insert(name.to_owned(), (target.clone(), member.clone()));
        }
        if !is_type_name(&member) {
            // `const run = @import("async1.zig").run;`: a symbol import, so a bare `run()`
            // calls that file's `run`. The local name keeps its ordinary classification.
            if self.import_aliases.insert(name.to_owned()) {
                self.hir.imports.push(Import::new(
                    target,
                    Some(member),
                    Some(name.to_owned()),
                    false,
                    value.span(),
                ));
            }
            return None;
        }
        // Non-`pub` indirect type aliases (`const Request = httpz.Request;`) lower as
        // `TypeDecl::Alias` pointing to `httpz.Request` rather than a symbol import, so
        // nested member types like `Request.State` are not restricted to `httpz.zig`.
        if (!is_indirect || is_public) && self.import_aliases.insert(name.to_owned()) {
            self.hir.imports.push(Import::new(
                target,
                Some(member),
                Some(name.to_owned()),
                false,
                value.span(),
            ));
        }
        let _new = self.file_aliases.insert(name.to_owned());
        Some(Path::Type(name.to_owned()))
    }

    /// Classifies an `@import("...")`, emitting a HIR import for std and packages.
    fn import_path(&mut self, node: AstNode<'_>, alias: Option<&str>, is_public: bool) -> Path {
        let target = self.import_target(node);
        match target.as_str() {
            "std" | "builtin" => {
                self.ensure_import(&target, &target, node.span());
                Path::Std(target)
            }
            "" | "root" => Path::Module(Vec::new()),
            _ if has_zig_ext(&target) || target.starts_with('.') || target.contains('/') => {
                let Some(name) = alias else {
                    return Path::Module(Vec::new());
                };
                // The core maps the import to its file (`Adapter::resolve_import`), so
                // `name.member` resolves inside that file.
                let is_file_struct_import = FsPath::new(&target)
                    .file_stem()
                    .and_then(|stem| stem.to_str())
                    .is_some_and(|stem| stem_matches_type_name(stem, name));
                if self.import_aliases.insert(name.to_owned()) {
                    self.hir.imports.push(Import::new(
                        target.clone(),
                        is_file_struct_import.then(|| name.to_owned()),
                        Some(name.to_owned()),
                        false,
                        node.span(),
                    ));
                    // Emit a file-level re-export binding for `pub` relative imports so
                    // multi-hop namespace chains (`a.b.c`) through this file can step
                    // from `Package(this_file)` to the imported file or file-as-struct.
                    if is_public && self.frames.len() == 1 {
                        let synth_alias = if is_file_struct_import {
                            self.sym_import_alias(&target, name, node.span())
                        } else {
                            self.type_import_alias(&target, node.span())
                        };
                        self.hir.bindings.push(Binding::new(
                            name.to_owned(),
                            BindingSource::Alias {
                                target: synth_alias,
                            },
                            None,
                            self.file_span,
                            node.span(),
                        ));
                    }
                }
                let _new = self.file_aliases.insert(name.to_owned());
                let _prev_target = self
                    .file_import_targets
                    .insert(name.to_owned(), target.clone());
                // `const ThreadPool = @import("ThreadPool.zig");` imports a file-as-struct
                // whose type is conventionally named after the file.
                if is_file_struct_import {
                    Path::Type(name.to_owned())
                } else {
                    Path::Module(vec![name.to_owned()])
                }
            }
            _ => {
                let local = alias.unwrap_or(target.as_str()).to_owned();
                self.ensure_import(&target, &local, node.span());
                Path::Dep(local)
            }
        }
    }

    /// Returns the synthetic alias `@import("file.zig")` of a whole-file import used inline,
    /// emitting the import once.
    fn file_import_alias(&mut self, target: &str, span: Span) -> String {
        let alias = format!("@import(\"{target}\")");
        self.ensure_import(target, &alias, span);
        alias
    }

    /// Returns a dot-free synthetic alias for a whole-file import used in a type alias
    /// target (`pub const Url = @import("url.zig").Url;`), emitting the import once.
    fn type_import_alias(&mut self, target: &str, span: Span) -> String {
        let encoded: String = target
            .chars()
            .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
            .collect();
        let alias = format!("__zig_file_{encoded}");
        self.ensure_import(target, &alias, span);
        alias
    }

    /// Returns a dot-free synthetic alias for a file-as-struct symbol import
    /// (`pub const Engine = @import("core/Engine.zig");`), emitting the import once.
    /// If the target file declares a type named `symbol`, the core resolves it to that
    /// type; otherwise it falls back to the target file as a package namespace.
    fn sym_import_alias(&mut self, target: &str, symbol: &str, span: Span) -> String {
        let encoded: String = target
            .chars()
            .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
            .collect();
        let alias = format!("__zig_sym_{encoded}");
        if self.import_aliases.insert(alias.clone()) {
            self.hir.imports.push(Import::new(
                target.to_owned(),
                Some(symbol.to_owned()),
                Some(alias.clone()),
                false,
                span,
            ));
        }
        alias
    }

    /// Returns `true` if `type_name` is a multi-hop dotted path rooted at a relative file
    /// import (`a.b.Type`) without slice/generic syntax.
    fn is_multi_hop_file_type(&self, type_name: &str) -> bool {
        if type_name.starts_with('[') || type_name.contains('[') {
            return false;
        }
        let mut parts = type_name.split('.');
        let Some(root) = parts.next() else {
            return false;
        };
        let has_second = parts.next().is_some();
        let has_third = parts.next().is_some();
        has_second && has_third && self.file_aliases.contains(root)
    }

    /// Builds a [`BindingSource`] for an explicit type annotation, using expression-chain
    /// resolution for multi-hop file-import paths (`a.b.Type`) and falling back to it for
    /// two-segment file-alias paths (`Alias.Member`).
    fn explicit_binding_source(&self, type_name: String) -> Option<BindingSource> {
        if type_name.is_empty() {
            return None;
        }
        if self.is_multi_hop_file_type(&type_name) {
            return Some(BindingSource::FieldAccess { expr: type_name });
        }
        if !type_name.starts_with('[')
            && !type_name.contains('[')
            && let Some((root, _)) = type_name.split_once('.')
            && self.file_aliases.contains(root)
        {
            return Some(BindingSource::OrFallback {
                declared: Some(type_name.clone()),
                fallback: Box::new(BindingSource::FieldAccess { expr: type_name }),
            });
        }
        Some(BindingSource::ExplicitType { type_name })
    }

    /// Rewrites a 3+-segment file-import type (`root.sub.Type` or `Alias.sub.Type` where
    /// `Alias = root.Alias`) into a synthetic `self::root::sub` re-export import plus
    /// `__zig_mod_root_sub.Type`, so `uhdiff-index`'s `bind_reexported_module_imports`
    /// resolves the module chain to its exact target file without relying on workspace-unique
    /// short names.
    fn module_chain_type_alias(&mut self, type_name: String, span: Span) -> String {
        if let Some(elem) = type_name.strip_prefix("[]") {
            let rewritten = self.module_chain_type_alias(elem.to_owned(), span);
            return format!("[]{rewritten}");
        }
        if type_name.starts_with('[') || type_name.contains('[') {
            return type_name;
        }
        let expanded = if let Some((first, rest)) = type_name.split_once('.')
            && let Some(prefix) = self.alias_chains.get(first)
        {
            format!("{prefix}.{rest}")
        } else {
            type_name.clone()
        };
        let Some((module_path, tail)) = expanded.rsplit_once('.') else {
            return type_name;
        };
        let Some((root, _)) = module_path.split_once('.') else {
            return type_name;
        };
        if !self.file_import_targets.contains_key(root) {
            return type_name;
        }
        let import_path = format!("self::{}", module_path.replace('.', "::"));
        let alias = format!("__zig_mod_{}", module_path.replace('.', "_"));
        self.ensure_import(&import_path, &alias, span);
        let mod_target = format!("{alias}.{tail}");
        // When `module_path` contains a `TitleCase` segment (e.g. `std.Io` vs `vsr.Header`),
        // it may name either a file module (`Io.zig`) or a struct type (`Header`). Emit a
        // synthetic alias carrying both the module-chain target and the original dotted
        // type path as an embedded fallback so whichever exists resolves cleanly.
        if module_path.split('.').any(is_type_name) {
            let synth_name = format!("__zig_ty_{}", type_name.replace('.', "_"));
            if self.synth_type_aliases.insert(synth_name.clone()) {
                self.hir.types.push(TypeDecl::new(
                    synth_name.clone(),
                    TypeKind::Alias,
                    Vec::new(),
                    vec![Field::new(None, type_name, span)],
                    Vec::new(),
                    Some(mod_target),
                    span,
                ));
            }
            return synth_name;
        }
        mod_target
    }

    /// Returns the return type text of a function-pointer type expression
    /// (`*const fn (...) ReturnType`), if it names a non-void return type.
    fn fn_ptr_return_type(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.pointer_type || kind == ks.nullable_type {
            let inner = last_type_child(node)?;
            return self.fn_ptr_return_type(inner);
        }
        if kind == ks.function_signature {
            let ret = node.child_by_field_id(fields().type_)?;
            let text = self.type_text(ret);
            return (!text.is_empty() && !matches!(text.as_str(), "void" | "noreturn"))
                .then_some(text);
        }
        None
    }

    /// Emits a HIR import of `path` under `alias` once.
    fn ensure_import(&mut self, path: &str, alias: &str, span: Span) {
        if self.import_aliases.insert(alias.to_owned()) {
            self.hir.imports.push(Import::new(
                path.to_owned(),
                None,
                Some(alias.to_owned()),
                false,
                span,
            ));
        }
    }

    /// Returns the string argument of an `@import("...")` builtin.
    fn import_target(&self, node: AstNode<'_>) -> String {
        first_builtin_arg(node)
            .filter(|arg| arg.kind_id() == kinds().string)
            .map_or_else(String::new, |arg| {
                self.text(arg).trim_matches('"').to_owned()
            })
    }

    /// Returns the `@name` of a builtin call node.
    fn builtin_name(&self, node: AstNode<'_>) -> &'src str {
        let bi_kind = kinds().builtin_identifier;
        find_named_child(node, |child| child.kind_id() == bi_kind)
            .map_or("", |ident| self.text(ident))
    }

    /// Resolves `@This()` to the innermost container.
    fn this_path(&self) -> Path {
        match self.containers.last() {
            Some(Some(name)) => Path::Type(name.clone()),
            Some(None) | None => Path::Module(Vec::new()),
        }
    }

    /// Statically classifies an expression.
    fn resolve(&self, node: AstNode<'_>) -> Path {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.identifier {
            return self.lookup(self.text(node));
        }
        if kind == ks.field_expression {
            let (Some(object), Some(member_node)) = two_fields(node, fs.object, fs.member) else {
                return Path::Unknown;
            };
            let member = self.text(member_node);
            if ks.is_container_kind(object.kind_id()) {
                return self.anon_container_member_path(object, member);
            }
            return self.member_of(self.resolve(object), member);
        }
        if kind == ks.call_expression {
            return self.call_result(node);
        }
        if kind == ks.try_expression
            || kind == ks.parenthesized_expression
            || kind == ks.dereference_expression
            || kind == ks.null_coercion_expression
            || kind == ks.comptime_expression
            || kind == ks.nosuspend_expression
            || kind == ks.unary_expression
            || kind == ks.pointer_type
            || kind == ks.nullable_type
        {
            return last_named_child(node).map_or(Path::Unknown, |inner| self.resolve(inner));
        }
        if kind == ks.index_expression {
            return match node
                .child_by_field_id(fs.object)
                .map(|object| self.resolve(object))
            {
                Some(Path::Raw(text)) => Path::Raw(format!("{text}[0]")),
                Some(
                    Path::Std(_)
                    | Path::Dep(_)
                    | Path::Type(_)
                    | Path::Member(_, _)
                    | Path::Module(_)
                    | Path::Param(_)
                    | Path::FnAlias(_)
                    | Path::Unknown,
                )
                | None => Path::Unknown,
            };
        }
        if kind == ks.builtin_function {
            return self.builtin_path(node);
        }
        // `!self.done()` parses as an inferred error union over `self`.
        if kind == ks.error_union_type {
            let (err_node, ok_node) = two_fields(node, fs.error, fs.ok);
            if err_node.is_none() {
                return ok_node.map_or(Path::Unknown, |inner| self.resolve(inner));
            }
        }
        Path::Unknown
    }

    /// Resolves `base.member`.
    fn member_of(&self, base: Path, member: &str) -> Path {
        let is_type = is_type_name(member) || self.container_names.contains(member);
        match base {
            Path::Std(path) => Path::Std(format!("{path}.{member}")),
            Path::Dep(path) => Path::Dep(format!("{path}.{member}")),
            Path::Type(owner) => {
                if is_type {
                    Path::Type(self.member_type_name(&owner, member))
                } else {
                    Path::Member(owner, member.to_owned())
                }
            }
            Path::Member(owner, field) => {
                if is_type {
                    Path::Type(format!("{owner}.{field}.{member}"))
                } else {
                    Path::Raw(format!("{owner}.{field}.{member}"))
                }
            }
            Path::Module(mut segments) => {
                if is_type {
                    let qualified = if segments
                        .first()
                        .is_some_and(|root| self.file_aliases.contains(root))
                    {
                        format!("{}.{member}", segments.join("."))
                    } else {
                        member.to_owned()
                    };
                    Path::Type(qualified)
                } else {
                    segments.push(member.to_owned());
                    Path::Module(segments)
                }
            }
            Path::Param(_) => {
                if is_type {
                    Path::Type(member.to_owned())
                } else {
                    Path::Module(vec![member.to_owned()])
                }
            }
            Path::Raw(text) | Path::FnAlias(text) => Path::Raw(format!("{text}.{member}")),
            Path::Unknown => Path::Unknown,
        }
    }

    /// Resolves `(struct { fn helper(...) ... }).helper` to `Path::Type("helper")` if
    /// `helper` returns `type`, or `Path::FnAlias("helper")` if it is a regular function.
    fn anon_container_member_path(&self, container: AstNode<'_>, member: &str) -> Path {
        let ks = kinds();
        let fs = fields();
        let mut found = Path::Unknown;
        for_each_named_child(container, |child| {
            if found != Path::Unknown || child.kind_id() != ks.function_declaration {
                return;
            }
            let (name_node, ret_node) = two_fields(child, fs.name, fs.type_);
            if name_node.is_some_and(|n| self.text(n) == member) {
                if ret_node.is_some_and(|ret| self.text(ret) == "type") {
                    found = Path::Type(member.to_owned());
                } else {
                    found = Path::FnAlias(member.to_owned());
                }
            }
        });
        found
    }

    /// Names nested type `member` of container type `owner` (`Request.State`,
    /// `TestMiddleware.Config`), dropping the file-as-struct root (`Self.Node` -> `Node`).
    fn member_type_name(&self, owner: &str, member: &str) -> String {
        if self.containers.first().and_then(Option::as_deref) == Some(owner) {
            member.to_owned()
        } else {
            format!("{owner}.{member}")
        }
    }

    /// Classifies the value produced by a call expression.
    fn call_result(&self, node: AstNode<'_>) -> Path {
        let Some(raw_function) = node.child_by_field_id(fields().function) else {
            return Path::Unknown;
        };
        let function = Self::unwrap_negated_callee(raw_function);
        let resolved_fn = self.resolve(function);
        if self.is_local_type_instance(node) && !matches!(resolved_fn, Path::Member(_, _)) {
            return Path::Type(self.text(function).to_owned());
        }
        match resolved_fn {
            Path::Std(path) => Path::Std(path),
            Path::Dep(path) => Path::Dep(path),
            Path::Type(name) => Path::Type(name),
            Path::FnAlias(target) => Path::Raw(format!("{target}()")),
            Path::Member(owner, member) => {
                if is_type_name(&member) {
                    Path::Type(self.member_type_name(&owner, &member))
                } else {
                    Path::Raw(format!("{owner}.{member}()"))
                }
            }
            Path::Raw(text) => {
                if !text.ends_with(')') && is_type_name(normalize_tail(&text)) {
                    Path::Type(text)
                } else {
                    Path::Raw(format!("{text}()"))
                }
            }
            Path::Module(segments) => match segments.as_slice() {
                [prefix @ .., callee]
                    if !prefix.is_empty()
                        && prefix
                            .first()
                            .is_some_and(|root| self.file_aliases.contains(root)) =>
                {
                    Path::Raw(format!("{}.{callee}()", prefix.join(".")))
                }
                [.., namespace, callee] => Path::Raw(format!("{namespace}.{callee}()")),
                [] | [_] => Path::Unknown,
            },
            Path::Param(_) | Path::Unknown => Path::Unknown,
        }
    }

    /// Classifies a builtin call used as a value.
    fn builtin_path(&self, node: AstNode<'_>) -> Path {
        match self.builtin_name(node) {
            "@This" => self.this_path(),
            "@as" => first_builtin_arg(node).map_or(Path::Unknown, |ty| self.resolve(ty)),
            "@import" => {
                let target = self.import_target(node);
                match target.as_str() {
                    "std" | "builtin" => Path::Std(target),
                    _ if has_zig_ext(&target)
                        || target.starts_with('.')
                        || target.contains('/')
                        || target.is_empty()
                        || target == "root" =>
                    {
                        Path::Module(Vec::new())
                    }
                    _ => Path::Dep(target),
                }
            }
            _ => Path::Unknown,
        }
    }

    // ---------------------------------------------------------------------------------
    // Types
    // ---------------------------------------------------------------------------------

    /// Renders a type expression as a core type string: pointers, optionals and error
    /// unions are dropped, slices/arrays become `[]T`, generic instantiations become
    /// `Name[Arg, ...]`, function types become `fn()`, and module/type-parameter prefixes
    /// collapse to the type name (`*xev.Loop` -> `Loop`).
    fn type_text(&self, node: AstNode<'_>) -> String {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.pointer_type {
            return last_type_child(node).map_or_else(String::new, |inner| {
                let elem = self.type_text(inner);
                if !elem.is_empty() && self.text(node).trim_start().starts_with("[*") {
                    format!("[]{elem}")
                } else {
                    elem
                }
            });
        }
        if kind == ks.nullable_type {
            return last_type_child(node).map_or_else(String::new, |inner| self.type_text(inner));
        }
        if kind == ks.slice_type || kind == ks.array_type {
            return last_type_child(node).map_or_else(String::new, |inner| {
                let elem = self.type_text(inner);
                if elem.is_empty() {
                    elem
                } else {
                    format!("[]{elem}")
                }
            });
        }
        if kind == ks.error_union_type {
            return node
                .child_by_field_id(fields().ok)
                .map_or_else(String::new, |ok| self.type_text(ok));
        }
        if kind == ks.builtin_type {
            return self.text(node).to_owned();
        }
        if kind == ks.function_signature {
            return "fn()".to_owned();
        }
        if kind == ks.parenthesized_expression || kind == ks.comptime_type_expression {
            return last_named_child(node).map_or_else(String::new, |inner| self.type_text(inner));
        }
        if kind == ks.if_expression || kind == ks.if_statement || kind == ks.if_type_expression {
            return self.if_type_text(node);
        }
        if kind == ks.block
            || kind == ks.block_expression
            || kind == ks.labeled_statement
            || kind == ks.labeled_type_expression
        {
            return block_break_value(node).map_or_else(String::new, |val| self.type_text(val));
        }
        if kind == ks.call_expression {
            return self.generic_type_text(node);
        }
        if kind == ks.field_expression && has_fn_signature_root(node) {
            return "fn()".to_owned();
        }
        if kind == ks.identifier || kind == ks.field_expression || kind == ks.builtin_function {
            return path_type_text(self.resolve(node));
        }
        String::new()
    }

    /// Returns the first non-trivial (`!= void`, `!= noreturn`) branch AST node of a comptime
    /// `if` expression in type position.
    fn if_type_arm_node<'tree>(&self, node: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let cond_field = fields().condition;
        let mut chosen = None;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                let fid = cursor.field_id().map_or(0, NonZeroU16::get);
                if raw.is_named() && fid != cond_field {
                    let child = AstNode::new(raw);
                    let kid = child.kind_id();
                    let arm = if kid == ks.else_clause {
                        last_named_child(child)
                    } else if kid != ks.payload && kid != ks.comment {
                        Some(child)
                    } else {
                        None
                    };
                    if let Some(arm_node) = arm {
                        let text = self.type_text(arm_node);
                        if !text.is_empty() && !matches!(text.as_str(), "void" | "noreturn") {
                            chosen = Some(arm_node);
                            break;
                        }
                    }
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        chosen
    }

    /// Renders a comptime `if` expression in type position (`if (cond) void else RealType`),
    /// returning the first non-trivial branch type.
    fn if_type_text(&self, node: AstNode<'_>) -> String {
        self.if_type_arm_node(node)
            .map_or_else(String::new, |arm| self.type_text(arm))
    }

    /// Renders a generic type instantiation (`queue.Intrusive(Completion)`).
    fn generic_type_text(&self, node: AstNode<'_>) -> String {
        node.child_by_field_id(fields().function)
            .map_or_else(String::new, |function| {
                self.generic_with_head(function, node)
            })
    }

    /// Renders the generic instantiation `call` whose callee is `head`. The grammar parses
    /// `[]const Param(Id)` as a call whose callee is the slice type `[]const Param`, so a
    /// pointer, optional, slice or array prefix on the callee wraps the instantiation.
    fn generic_with_head(&self, head: AstNode<'_>, call: AstNode<'_>) -> String {
        let ks = kinds();
        let kind = head.kind_id();
        if kind == ks.pointer_type {
            return last_type_child(head).map_or_else(String::new, |inner| {
                let elem = self.generic_with_head(inner, call);
                if !elem.is_empty() && self.text(head).trim_start().starts_with("[*") {
                    format!("[]{elem}")
                } else {
                    elem
                }
            });
        }
        if kind == ks.error_union_type {
            return head
                .child_by_field_id(fields().ok)
                .map_or_else(String::new, |ok| self.generic_with_head(ok, call));
        }
        if kind == ks.nullable_type {
            return last_type_child(head)
                .map_or_else(String::new, |inner| self.generic_with_head(inner, call));
        }
        if kind == ks.slice_type || kind == ks.array_type {
            return last_type_child(head).map_or_else(String::new, |inner| {
                let elem = self.generic_with_head(inner, call);
                if elem.is_empty() {
                    elem
                } else {
                    format!("[]{elem}")
                }
            });
        }
        self.generic_instance(head, call)
    }

    /// Renders `function(args...)` as `Name[Arg, ...]`.
    fn generic_instance(&self, function: AstNode<'_>, node: AstNode<'_>) -> String {
        let base = path_type_text(self.resolve(function));
        if base.is_empty() || base.ends_with(')') {
            return String::new();
        }
        let mut args = Vec::new();
        for_each_call_arg(node, |arg| args.push(self.type_text(arg)));
        if args.iter().all(String::is_empty) {
            base
        } else {
            format!("{base}[{}]", args.join(", "))
        }
    }
}

/// Renders a resolved path used in type position.
fn path_type_text(path: Path) -> String {
    match path {
        Path::Std(text) | Path::Dep(text) | Path::Type(text) | Path::Param(text) => text,
        Path::Member(_, member) => member,
        Path::Module(segments) => segments.last().cloned().unwrap_or_default(),
        Path::Raw(text) => {
            if text.ends_with(')') {
                String::new()
            } else {
                normalize_tail(&text).to_owned()
            }
        }
        Path::FnAlias(_) | Path::Unknown => String::new(),
    }
}

/// Unwraps optional (`?`), pointer (`*`), slice (`[]`), or array (`[N]`) prefixes around an
/// inline container declaration (`progress: ?union(enum) { ... }`), returning `(container, is_slice)`.
fn unwrap_inline_container(mut node: AstNode<'_>) -> Option<(AstNode<'_>, bool)> {
    let ks = kinds();
    let mut is_slice = false;
    loop {
        let kind = node.kind_id();
        if ks.is_container_kind(kind) {
            return Some((node, is_slice));
        }
        if kind == ks.slice_type || kind == ks.array_type {
            is_slice = true;
            node = last_type_child(node)?;
        } else if kind == ks.nullable_type || kind == ks.pointer_type {
            node = last_type_child(node)?;
        } else {
            return None;
        }
    }
}

/// Returns the value expression of the last `break` inside a block or labeled block expression
/// (`T: { ... break :T TreeType(Table, Storage); }`).
fn block_break_value(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let kind = node.kind_id();
    let block = if kind == ks.labeled_statement || kind == ks.labeled_type_expression {
        find_named_child(node, |child| {
            let ck = child.kind_id();
            ck == ks.block || ck == ks.block_expression
        })?
    } else if kind == ks.block || kind == ks.block_expression {
        node
    } else {
        return None;
    };
    let mut last_break = None;
    for_each_named_child(block, |stmt| {
        if stmt.kind_id() == ks.break_expression {
            last_break = Some(stmt);
        } else if let Some(found) =
            find_named_child(stmt, |child| child.kind_id() == ks.break_expression)
        {
            last_break = Some(found);
        } else {
            // Not a break statement.
        }
    });
    let break_expr = last_break?;
    let mut last_val = None;
    for_each_named_child(break_expr, |child| {
        let child_kind = child.kind_id();
        if child_kind != ks.break_label && child_kind != ks.comment {
            last_val = Some(child);
        }
    });
    last_val
}

/// Returns `true` if a `.zig` file stem matches a `TitleCase` file-as-struct import alias
/// (either exact `ThreadPool` == `ThreadPool` or `snake_case` `static_allocator` == `StaticAllocator`).
fn stem_matches_type_name(stem: &str, name: &str) -> bool {
    if !is_type_name(name) {
        return false;
    }
    stem.bytes()
        .filter(|&byte| byte != b'_')
        .map(|byte| byte.to_ascii_lowercase())
        .eq(name.bytes().map(|byte| byte.to_ascii_lowercase()))
}

/// Wraps a non-empty type string as an explicit-type binding source.
fn explicit(type_name: String) -> Option<BindingSource> {
    (!type_name.is_empty()).then_some(BindingSource::ExplicitType { type_name })
}

/// Returns the last `.`-separated segment of `text`.
fn normalize_tail(text: &str) -> &str {
    text.rsplit('.').next().unwrap_or(text)
}

/// Returns `true` for Zig's `TitleCase` type-naming convention.
fn is_type_name(name: &str) -> bool {
    name.starts_with(|ch: char| ch.is_ascii_uppercase())
}

/// Maps a container node to a [`TypeKind`].
fn container_kind(node: AstNode<'_>, text: &str) -> TypeKind {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.enum_declaration || kind == ks.error_set_declaration {
        TypeKind::Enum
    } else if kind == ks.union_declaration {
        let head = text.split('{').next().unwrap_or("");
        if head.contains('(') {
            TypeKind::Enum
        } else {
            TypeKind::Struct
        }
    } else {
        TypeKind::Struct
    }
}

/// Returns `true` if a rendered type names a possible project type (not `std`/`builtin`, `TitleCase`).
fn is_workspace_type_text(text: &str) -> bool {
    !text.starts_with("std.")
        && !text.starts_with("builtin.")
        && normalize_tail(text).starts_with(|ch: char| ch.is_ascii_uppercase())
}

/// Returns `true` for `*const fn (..) mod.Ret`, which the grammar parses as a member access
/// on a pointer-to-function-signature.
fn has_fn_signature_root(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.function_signature {
        true
    } else if kind == ks.field_expression {
        node.child_by_field_id(fields().object)
            .is_some_and(has_fn_signature_root)
    } else if kind == ks.pointer_type || kind == ks.nullable_type {
        last_type_child(node).is_some_and(has_fn_signature_root)
    } else {
        false
    }
}

/// Returns the element/pointee type child of a pointer, optional, slice or array type.
fn last_type_child(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let mut last = None;
    for_each_named_child(node, |child| {
        let kid = child.kind_id();
        if kid != ks.byte_alignment
            && kid != ks.address_space
            && kid != ks.comment
            && kid != ks.integer
        {
            last = Some(child);
        }
    });
    last
}

/// Returns the scrutinee expression of the `switch_expression` enclosing `switch_case`.
fn switch_scrutinee(switch_case: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let parent = switch_case.parent()?;
    if parent.kind_id() != ks.switch_expression {
        return None;
    }
    find_named_child(parent, |child| {
        let kid = child.kind_id();
        kid != ks.block_label && kid != ks.switch_case && kid != ks.comment
    })
}

/// Returns the arm result expression of a `switch_case` (the named child after `=>`,
/// skipping any `payload`).
fn switch_case_body(switch_case: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let mut seen_arrow = false;
    let mut result = None;
    for_each_child(switch_case, |child| {
        if result.is_some() {
            return;
        }
        let kid = child.kind_id();
        if seen_arrow && child.is_named() && kid != ks.payload && kid != ks.comment {
            result = Some(child);
        } else if kid == ks.arrow_tok {
            seen_arrow = true;
        } else {
            // Other child before or after `=>`.
        }
    });
    result
}

/// Returns `true` if an import target names a `.zig` file.
fn has_zig_ext(target: &str) -> bool {
    FsPath::new(target)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("zig"))
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{self, BindingSource, CallableKind, TypeKind, Visibility};

    use super::file;

    fn lower(source: &str) -> hir::File {
        file(source).expect("Zig source should lower")
    }

    fn calls(hir: &hir::File) -> Vec<(Option<String>, String)> {
        hir.calls
            .iter()
            .map(|call| (call.qualifier.clone(), call.callee.clone()))
            .collect()
    }

    fn call(qualifier: Option<&str>, callee: &str) -> (Option<String>, String) {
        (qualifier.map(str::to_owned), callee.to_owned())
    }

    #[test]
    fn std_imports_and_calls_stay_qualified() {
        let hir = lower(
            "const std = @import(\"std\");\nconst assert = std.debug.assert;\n\
             fn f() void { assert(true); std.posix.close(3); }\n",
        );
        assert_eq!(hir.imports.len(), 1);
        assert_eq!(hir.imports[0].alias.as_deref(), Some("std"));
        let got = calls(&hir);
        assert!(got.contains(&call(Some("std.debug"), "assert")));
        assert!(got.contains(&call(Some("std.posix"), "close")));
    }

    #[test]
    fn containers_fields_and_methods() {
        let hir = lower(
            "const Loop = struct {\n  queue: *Queue,\n  items: []Item,\n  \
             pub fn init() Loop { return .{}; }\n  pub fn run(self: *Loop) void { self.tick(); }\n  \
             fn tick(self: *Loop) void { _ = self; }\n};\n\
             const Kind = enum { a, b };\nconst Op = union(enum) { a: u8 };\n",
        );
        let lp = hir.types.iter().find(|ty| ty.name == "Loop").expect("Loop");
        assert_eq!(lp.kind, TypeKind::Struct);
        let field_types: Vec<&str> = lp.fields.iter().map(|fd| fd.type_name.as_str()).collect();
        assert_eq!(field_types, vec!["Queue", "[]Item"]);
        assert_eq!(lp.methods, vec!["init", "run", "tick"]);
        let kinds: Vec<TypeKind> = hir
            .types
            .iter()
            .filter(|ty| ty.name != "Loop")
            .map(|ty| ty.kind)
            .collect();
        assert_eq!(kinds, vec![TypeKind::Enum, TypeKind::Enum]);
        let run = hir
            .callables
            .iter()
            .find(|cb| cb.name == "run")
            .expect("run");
        assert_eq!(run.owner_type.as_deref(), Some("Loop"));
        assert_eq!(run.kind, CallableKind::Method);
        assert!(calls(&hir).contains(&call(Some("self"), "tick")));
        assert!(hir.bindings.iter().any(|bd| bd.name == "self"
            && bd.source
                == BindingSource::ExplicitType {
                    type_name: "Loop".to_owned()
                }));
    }

    #[test]
    fn file_struct_owns_root_functions() {
        let hir = lower(
            "const Self = @This();\nlen: usize,\npub fn push(self: *Self) void { self.grow(); }\n\
             fn grow(self: *Self) void { _ = self; }\n",
        );
        let ty = hir
            .types
            .iter()
            .find(|ty| ty.name == "Self")
            .expect("file struct");
        assert_eq!(ty.methods, vec!["push", "grow"]);
        assert!(hir.bindings.iter().any(|bd| bd.name == "self"
            && bd.source
                == BindingSource::ExplicitType {
                    type_name: "Self".to_owned()
                }));
    }

    #[test]
    fn namespace_files_have_free_functions() {
        let hir = lower("const Self = @This();\npub fn a() void { b(); }\nfn b() void {}\n");
        assert_eq!(hir.types.len(), 0);
        assert!(hir.callables.iter().all(|cb| cb.owner_type.is_none()));
        assert!(calls(&hir).contains(&call(None, "b")));
    }

    #[test]
    fn module_alias_calls_keep_the_import_qualifier() {
        let hir = lower(
            "const posix = @import(\"posix.zig\");\nconst xev = @import(\"main.zig\");\n\
             fn f() void { posix.socket(); xev.Loop.init(); }\n",
        );
        let got = calls(&hir);
        assert!(got.contains(&call(Some("posix"), "socket")), "{got:?}");
        assert!(got.contains(&call(Some("xev.Loop"), "init")), "{got:?}");
        assert_eq!(hir.imports.len(), 2);
    }

    #[test]
    fn locals_get_typed_bindings() {
        let hir = lower(
            "const Foo = struct { fn init() Foo { return .{}; } fn go(self: Foo) void { _ = self; } };\n\
             fn f() !void {\n  var a = Foo.init();\n  const b: *Foo = &a;\n  const c = Foo{};\n  \
             const d = try a.make();\n  a.go(); b.go(); c.go(); d.go();\n}\n",
        );
        let source = |name: &str| {
            hir.bindings
                .iter()
                .find(|bd| bd.name == name)
                .map(|bd| bd.source.clone())
        };
        assert_eq!(
            source("a"),
            Some(BindingSource::CallReturn {
                expr: "Foo.init()".to_owned(),
                return_index: 0
            })
        );
        assert_eq!(
            source("b"),
            Some(BindingSource::ExplicitType {
                type_name: "Foo".to_owned()
            })
        );
        assert_eq!(
            source("c"),
            Some(BindingSource::ExplicitType {
                type_name: "Foo".to_owned()
            })
        );
        assert_eq!(
            source("d"),
            Some(BindingSource::CallReturn {
                expr: "a.make()".to_owned(),
                return_index: 0
            })
        );
        assert!(calls(&hir).contains(&call(Some("Foo"), "init")));
    }

    #[test]
    fn type_functions_declare_generic_types() {
        let hir = lower(
            "pub fn Queue(comptime T: type) type {\n  return struct {\n    head: ?*T = null,\n    \
             const Self = @This();\n    pub fn push(self: *Self, v: *T) void { _ = v; self.grow(); }\n    \
             fn grow(self: *Self) void { _ = self; }\n  };\n}\n",
        );
        let ty = hir
            .types
            .iter()
            .find(|ty| ty.name == "Queue")
            .expect("Queue");
        assert_eq!(ty.type_params, vec!["T"]);
        assert_eq!(ty.methods, vec!["push", "grow"]);
        let push = hir
            .callables
            .iter()
            .find(|cb| cb.name == "push")
            .expect("push");
        assert_eq!(push.owner_type.as_deref(), Some("Queue"));
        assert!(calls(&hir).contains(&call(Some("self"), "grow")));
    }

    #[test]
    fn type_function_instances_are_aliases_and_slice_element_types() {
        let hir = lower(
            "pub const Form = struct { v: u8 };\n\
             fn KeyValue(comptime V: type) type {\n  return struct { values: []V };\n}\n\
             pub const FormKeyValue = KeyValue(Form);\n\
             fn f(items: []const KeyValue(Form), one: ?*KeyValue(Form)) void { _ = items; _ = one; }\n",
        );
        let alias = hir
            .types
            .iter()
            .find(|ty| ty.name == "FormKeyValue")
            .expect("FormKeyValue");
        assert_eq!(alias.kind, TypeKind::Alias);
        assert_eq!(alias.alias_target.as_deref(), Some("KeyValue[Form]"));
        assert_eq!(alias.fields.len(), 1);
        assert_eq!(alias.fields[0].type_name, "Form");
        let func = hir.callables.iter().find(|cb| cb.name == "f").expect("f");
        let param_types: Vec<&str> = func
            .params
            .iter()
            .map(|param| param.type_name.as_str())
            .collect();
        assert_eq!(param_types, ["[]KeyValue[Form]", "KeyValue[Form]"]);
    }

    #[test]
    fn tests_and_builtins() {
        let hir = lower(
            "fn helper() u32 { return 1; }\ntest \"adds\" { const x = @as(u32, helper()); _ = x; }\n",
        );
        let test_fn = hir.callables.iter().find(|cb| cb.is_test).expect("test");
        assert_eq!(test_fn.name, "test adds");
        assert_eq!(calls(&hir), vec![call(None, "helper")]);
    }

    #[test]
    fn for_and_if_payloads_are_bound() {
        let hir = lower(
            "fn f(items: []Item, opt: ?*Item) void {\n  for (items) |it| it.go();\n  \
             if (opt) |o| o.go();\n  for (0..3) |i| _ = i;\n}\n",
        );
        let source = |name: &str| {
            hir.bindings
                .iter()
                .find(|bd| bd.name == name)
                .map(|bd| bd.source.clone())
        };
        assert_eq!(
            source("it"),
            Some(BindingSource::CollectionElem {
                collection: "items".to_owned()
            })
        );
        assert_eq!(
            source("o"),
            Some(BindingSource::Alias {
                target: "opt".to_owned()
            })
        );
        assert_eq!(source("i"), None);
    }

    #[test]
    fn callback_args_name_file_functions() {
        let hir = lower("fn cb() void {}\nfn f(l: *Loop) void { l.run(cb); }\n");
        let run = hir.calls.iter().find(|cs| cs.callee == "run").expect("run");
        assert_eq!(run.callback_args, vec!["cb"]);
    }

    #[test]
    fn assignments_and_negations_are_walked() {
        let hir = lower(
            "fn g() u32 { return 1; }\nconst S = struct {\n  v: u32,\n  fn done(self: S) bool { return self.v == 0; }\n  \
             fn f(self: *S) void {\n    self.v = g();\n    if (!self.done()) {}\n  }\n};\n",
        );
        assert_eq!(
            calls(&hir),
            vec![call(None, "g"), call(Some("self"), "done")]
        );
    }

    #[test]
    fn fn_pointer_params_are_callable_typed() {
        let hir = lower("fn f(comptime cb: *const fn (u8) mod.Action) void { cb(1); }\n");
        let param = hir.bindings.iter().find(|bd| bd.name == "cb").expect("cb");
        assert_eq!(
            param.source,
            BindingSource::ExplicitType {
                type_name: "fn()".to_owned()
            }
        );
    }

    #[test]
    fn union_tags_and_error_sets_are_component_types() {
        let hir = lower(
            "const std = @import(\"std\");\nconst Op = enum { a };\nconst AErr = error{Bad};\n\
             const R = union(Op) { a: AErr!usize, b: std.posix.E!void };\n",
        );
        let union_decl = hir.types.iter().find(|ty| ty.name == "R").expect("R");
        let refs: Vec<&str> = union_decl
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(refs, vec!["Op", "usize", "AErr", "void"]);
    }

    #[test]
    fn file_imports_qualify_their_types() {
        let hir = lower(
            "const queue = @import(\"../queue.zig\");\nconst Api = @import(\"api.zig\").Xev;\n\
             const L = struct { q: queue.Intrusive(L), x: Api };\n",
        );
        let imports: Vec<(&str, Option<&str>, Option<&str>)> = hir
            .imports
            .iter()
            .map(|import| {
                (
                    import.path.as_str(),
                    import.symbol.as_deref(),
                    import.alias.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            imports,
            vec![
                ("../queue.zig", None, Some("queue")),
                ("api.zig", Some("Xev"), Some("Api")),
            ]
        );
        let decl = hir.types.iter().find(|ty| ty.name == "L").expect("L");
        let refs: Vec<&str> = decl
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(refs, vec!["queue.Intrusive[L]", "L", "Api"]);
    }

    #[test]
    fn error_set_merges_are_types() {
        let hir = lower(
            "const posix = @import(\"posix.zig\");\nconst A = error{X};\n\
             pub const E = A || posix.ReadError || error{Y};\n",
        );
        let decl = hir.types.iter().find(|ty| ty.name == "E").expect("E");
        let refs: Vec<&str> = decl
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(refs, vec!["A", "posix.ReadError"]);
    }

    #[test]
    fn visibility_and_static_flags() {
        let hir = lower(
            "const Loop = struct {\n  pub fn init() Loop { return .{}; }\n  \
             fn tick(self: *const Loop) void { _ = self; }\n};\n\
             export fn xev_init() void {}\nfn helper() void {}\n",
        );
        let find = |name: &str| {
            hir.callables
                .iter()
                .find(|cb| cb.name == name)
                .expect("callable")
        };
        assert_eq!(find("init").visibility, Visibility::Public);
        assert!(find("init").is_static);
        assert_eq!(find("tick").visibility, Visibility::File);
        assert!(!find("tick").is_static);
        assert_eq!(find("xev_init").visibility, Visibility::Public);
        assert_eq!(find("helper").visibility, Visibility::File);
        assert!(!find("helper").is_static);
    }

    #[test]
    fn member_function_imports_are_symbol_imports() {
        let hir = lower(
            "const run = @import(\"async1.zig\").run;\n\
             fn main() void { run(); @import(\"m.zig\").write(); }\n",
        );
        assert_eq!(hir.imports[0].path, "async1.zig");
        assert_eq!(hir.imports[0].symbol.as_deref(), Some("run"));
        assert_eq!(hir.imports[0].alias.as_deref(), Some("run"));
        let aliases: Vec<Option<&str>> = hir.imports.iter().map(|im| im.alias.as_deref()).collect();
        assert!(aliases.contains(&Some("@import(\"m.zig\")")), "{aliases:?}");
        let got = calls(&hir);
        assert!(
            got.contains(&call(Some("@import(\"async1.zig\")"), "run")),
            "{got:?}"
        );
        assert!(
            got.contains(&call(Some("@import(\"m.zig\")"), "write")),
            "{got:?}"
        );
    }

    #[test]
    fn nested_containers_get_qualified_names_and_outer_calls() {
        let hir = lower(
            "pub fn Xev(comptime T: type) type {\n  return struct {\n    \
             pub fn superset() void {}\n    pub const Loop = struct {\n      \
             fn init() void { superset(); deinit(); }\n      fn deinit() void {}\n    };\n  };\n}\n",
        );
        let lp = hir
            .types
            .iter()
            .find(|ty| ty.name == "Xev.Loop")
            .expect("Xev.Loop");
        assert_eq!(lp.display_name, None);
        let init = hir
            .callables
            .iter()
            .find(|cb| cb.name == "init")
            .expect("init");
        assert_eq!(init.owner_type.as_deref(), Some("Xev.Loop"));
        let got = calls(&hir);
        assert!(got.contains(&call(Some("Xev"), "superset")), "{got:?}");
        assert!(got.contains(&call(None, "deinit")), "{got:?}");
    }

    #[test]
    fn negated_bare_calls_unwrap_error_union_type() {
        let hir = lower(
            "fn isValidAuthority(host: []const u8) bool { _ = host; return true; }\n\
             fn check(host: []const u8) bool { if (!isValidAuthority(host)) return false; return true; }\n",
        );
        let got = calls(&hir);
        assert!(got.contains(&call(None, "isValidAuthority")), "{got:?}");
    }

    #[test]
    fn local_generic_aliases_and_qualified_generic_calls() {
        let hir = lower(
            "const worker = @import(\"worker.zig\");\n\
             fn Part(comptime Action: type) type {\n  return struct {\n    pub fn init() void {}\n  };\n}\n\
             const DispatchableAction = struct {};\n\
             fn run() void {\n  const P = Part(DispatchableAction);\n  P.init();\n  \
             Part(DispatchableAction).init();\n  worker.Blocking(*DispatchableAction, u8).init();\n}\n",
        );
        let got = calls(&hir);
        assert!(got.contains(&call(Some("Part"), "init")), "{got:?}");
        assert!(
            got.contains(&call(Some("worker.Blocking"), "init")),
            "{got:?}"
        );
    }

    #[test]
    fn typed_allocator_calls_produce_explicit_types() {
        let hir = lower(
            "const std = @import(\"std\");\nconst mod = @import(\"mod.zig\");\n\
             const Conn = struct {};\nconst Factory = struct {};\n\
             fn make(allocator: std.mem.Allocator, factory: *Factory, cfg: u32, src: []const u8) !void {\n\
               const conn = try allocator.create(Conn);\n\
               const sess = try allocator.create(mod.Session);\n\
               const buf = try allocator.alloc(u8, 64);\n\
               const copy = try allocator.dupe(Conn, src);\n\
               const other = try factory.create(cfg);\n\
               _ = conn; _ = sess; _ = buf; _ = copy; _ = other;\n}\n",
        );
        let source = |name: &str| {
            hir.bindings
                .iter()
                .find(|bd| bd.name == name)
                .map(|bd| bd.source.clone())
        };
        assert_eq!(
            source("conn"),
            Some(BindingSource::ExplicitType {
                type_name: "Conn".to_owned()
            })
        );
        assert_eq!(
            source("sess"),
            Some(BindingSource::ExplicitType {
                type_name: "mod.Session".to_owned()
            })
        );
        assert_eq!(
            source("buf"),
            Some(BindingSource::ExplicitType {
                type_name: "[]u8".to_owned()
            })
        );
        assert_eq!(
            source("copy"),
            Some(BindingSource::ExplicitType {
                type_name: "[]Conn".to_owned()
            })
        );
        assert_eq!(
            source("other"),
            Some(BindingSource::CallReturn {
                expr: "factory.create()".to_owned(),
                return_index: 0
            })
        );
    }

    #[test]
    fn switch_prong_payloads_and_comptime_switch_type_aliases() {
        let hir = lower(
            "const builtin = @import(\"builtin\");\n\
             const KQueue = struct { fn deinit(self: *KQueue) void { _ = self; } };\n\
             const EPoll = struct { fn deinit(self: *EPoll) void { _ = self; } };\n\
             pub const Loop = switch (builtin.os.tag) {\n\
               .macos => KQueue,\n\
               .linux => EPoll,\n\
               else => @compileError(\"unsupported\"),\n\
             };\n\
             const State = union(enum) { recv: KQueue, a: u8, b: u8 };\n\
             fn handle(state: State) void {\n\
               switch (state) {\n\
                 .recv => |conn| conn.deinit(),\n\
                 .a, .b => |multi| _ = multi,\n\
                 else => |other| _ = other,\n\
               }\n\
             }\n",
        );
        let lp = hir.types.iter().find(|ty| ty.name == "Loop").expect("Loop");
        assert_eq!(lp.kind, TypeKind::Alias);
        assert_eq!(lp.alias_target.as_deref(), None);
        let field_types: Vec<&str> = lp.fields.iter().map(|fd| fd.type_name.as_str()).collect();
        assert_eq!(field_types, vec!["KQueue", "EPoll"]);

        let source = |name: &str| {
            hir.bindings
                .iter()
                .find(|bd| bd.name == name)
                .map(|bd| bd.source.clone())
        };
        assert_eq!(
            source("conn"),
            Some(BindingSource::FieldAccess {
                expr: "state.recv".to_owned()
            })
        );
        assert_eq!(source("multi"), None);
        assert_eq!(source("other"), None);
    }

    #[test]
    fn two_hop_reexport_aliases_emit_symbol_imports() {
        let hir = lower(
            "const request = @import(\"request.zig\");\n\
             pub const Request = request.Request;\n\
             pub const parse = request.parse;\n",
        );
        let imports: Vec<(&str, Option<&str>, Option<&str>)> = hir
            .imports
            .iter()
            .map(|import| {
                (
                    import.path.as_str(),
                    import.symbol.as_deref(),
                    import.alias.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            imports,
            vec![
                ("request.zig", None, Some("request")),
                ("request.zig", Some("Request"), Some("Request")),
                ("request.zig", Some("parse"), Some("parse")),
            ]
        );
    }

    #[test]
    fn nested_type_is_qualified_and_does_not_shadow_reexport() {
        let hir = lower(
            "pub const Config = @import(\"c.zig\").Config;\n\
             const TestThing = struct {\n\
               const Config = struct {\n\
                 pub fn count(self: *const @This()) u32 { _ = self; return 7; }\n\
               };\n\
             };\n",
        );
        let reexport = hir
            .types
            .iter()
            .find(|ty| ty.name == "Config")
            .expect("reexported Config alias");
        assert_eq!(reexport.kind, TypeKind::Alias);
        assert_eq!(
            reexport.alias_target.as_deref(),
            Some("__zig_file_c_zig.Config")
        );
        let nested = hir
            .types
            .iter()
            .find(|ty| ty.name == "TestThing.Config")
            .expect("TestThing.Config");
        assert_eq!(nested.kind, TypeKind::Struct);
        assert_eq!(nested.methods, vec!["count"]);
        let count = hir
            .callables
            .iter()
            .find(|cb| cb.name == "count")
            .expect("count");
        assert_eq!(count.owner_type.as_deref(), Some("TestThing.Config"));
        assert!(!count.is_static);
    }

    #[test]
    fn pub_reexports_and_nested_type_aliases_emit_aliases_and_member_fields() {
        let hir = lower(
            "const Self = @This();\n\
             pub const Request = struct {\n\
               pub const State = Self.State;\n\
             };\n\
             pub const State = struct { pub fn init() void {} };\n",
        );
        let alias = hir
            .types
            .iter()
            .find(|ty| ty.name == "Request.State")
            .expect("Request.State");
        assert_eq!(alias.kind, TypeKind::Alias);
        assert_eq!(alias.alias_target.as_deref(), Some("State"));
        let req = hir
            .types
            .iter()
            .find(|ty| ty.name == "Request")
            .expect("Request");
        assert!(
            req.fields
                .iter()
                .any(|fd| fd.name.as_deref() == Some("State") && fd.type_name == "State"),
            "{:?}",
            req.fields
        );

        let consumer = lower(
            "const httpz = @import(\"httpz.zig\");\n\
             const Request = httpz.Request;\n\
             const Conn = struct { req_state: Request.State };\n",
        );
        assert_eq!(consumer.imports.len(), 1);
        let local_alias = consumer
            .types
            .iter()
            .find(|ty| ty.name == "Request")
            .expect("Request alias");
        assert_eq!(local_alias.kind, TypeKind::Alias);
        assert_eq!(local_alias.alias_target.as_deref(), Some("httpz.Request"));
        let conn = consumer
            .types
            .iter()
            .find(|ty| ty.name == "Conn")
            .expect("Conn");
        assert_eq!(conn.fields[0].type_name, "Request.State");
    }

    #[test]
    fn inline_container_fields_and_labeled_block_initializers() {
        let hir = lower(
            "const HTTPConn = struct { pub fn deinit(self: *HTTPConn) void { _ = self; } };\n\
             const Conn = struct {\n\
               protocol: union(enum) {\n\
                 http: *HTTPConn,\n\
               },\n\
               pub fn close(self: *Conn) void { _ = self; }\n\
             };\n\
             const List = struct { head: ?*Conn };\n\
             fn run(list: *List) void {\n\
               var cur = blk: {\n\
                 const head = list.head;\n\
                 break :blk head;\n\
               };\n\
               if (cur) |conn| {\n\
                 conn.protocol.http.deinit();\n\
                 conn.close();\n\
               }\n\
             }\n",
        );
        let conn = hir.types.iter().find(|ty| ty.name == "Conn").expect("Conn");
        assert!(
            conn.fields
                .iter()
                .any(|fd| fd.name.as_deref() == Some("protocol") && fd.type_name == "Conn.protocol"),
            "{:?}",
            conn.fields
        );
        let proto = hir
            .types
            .iter()
            .find(|ty| ty.name == "Conn.protocol")
            .expect("Conn.protocol");
        assert!(
            proto
                .fields
                .iter()
                .any(|fd| fd.name.as_deref() == Some("http") && fd.type_name == "HTTPConn"),
            "{:?}",
            proto.fields
        );
        let cur = hir
            .bindings
            .iter()
            .find(|bd| bd.name == "cur")
            .expect("cur");
        assert_eq!(
            cur.source,
            BindingSource::FieldAccess {
                expr: "list.head".to_owned()
            }
        );
    }

    #[test]
    fn std_allocator_typed_alloc_produces_slice_binding_and_index_call() {
        let hir = lower(
            "const std = @import(\"std\");\n\
             fn Worker(comptime F: anytype) type {\n\
               return struct { pub fn stop(self: *@This()) void { _ = self; } };\n\
             }\n\
             fn init(comptime F: anytype, allocator: std.mem.Allocator, count: usize) !void {\n\
               var arena = std.heap.ArenaAllocator.init(allocator);\n\
               const aa = arena.allocator();\n\
               const workers = try aa.alloc(Worker(F), count);\n\
               for (0..count) |idx| {\n\
                 workers[idx].stop();\n\
               }\n\
             }\n",
        );
        let workers = hir
            .bindings
            .iter()
            .find(|bd| bd.name == "workers")
            .expect("workers");
        assert_eq!(
            workers.source,
            BindingSource::ExplicitType {
                type_name: "[]Worker[F]".to_owned()
            }
        );
        let got = calls(&hir);
        assert!(got.contains(&call(Some("workers[0]"), "stop")), "{got:?}");
    }

    #[test]
    fn type_function_comptime_guards_walk_condition_and_scrutinee() {
        let hir = lower(
            "fn blockingMode() bool { return false; }\n\
             fn loopType() u8 { return 0; }\n\
             pub fn Server(comptime H: type) type {\n\
               _ = H;\n\
               return struct {\n\
                 const Worker = if (blockingMode()) u8 else u16;\n\
                 const Loop = switch (loopType()) { 0 => u8, else => u16 };\n\
               };\n\
             }\n",
        );
        let got = calls(&hir);
        assert!(got.contains(&call(None, "blockingMode")), "{got:?}");
        assert!(got.contains(&call(None, "loopType")), "{got:?}");
    }
}
