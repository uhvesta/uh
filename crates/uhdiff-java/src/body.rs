//! Callable bodies: local scopes, call sites, and receiver-chain lowering.

use alloc::borrow::Cow;
use core::num::NonZeroU16;

use uhdiff_hir::hir::{Binding, BindingSource, CallSite, TypeKind};
use uhdiff_hir::language::LambdaTarget;
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{
    AstNode, TreeCursor, enhanced_for_parts, fields, for_each_named_child,
    for_each_named_child_cursor, instanceof_parts, kinds, three_fields, two_fields,
    var_declarator_parts,
};
use crate::extract::{Frame, LambdaSite, Lowerer, Scope, simple_name};
use crate::fx::{FxHashMap, FxHashSet};
use crate::names;

impl Lowerer<'_> {
    /// Walks a statement or expression, emitting call sites and local bindings.
    pub(crate) fn walk(&mut self, node: AstNode<'_>) {
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor);
    }

    /// Walks the subtree focused by `cursor`, restoring `cursor` to that node on exit.
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let kind = node.kind_id();
        if ks.is_walk_leaf(kind) {
            return;
        }
        if kind == ks.method_invocation {
            self.lower_invocation(node);
        } else if kind == ks.object_creation_expression {
            self.lower_creation(node);
        } else if kind == ks.explicit_constructor_invocation {
            self.lower_explicit_ctor(node);
            self.walk_children_cursor(cursor);
        } else if kind == ks.method_reference {
            self.lower_method_ref(node);
            self.walk_children_cursor(cursor);
        } else if kind == ks.local_variable_declaration {
            self.lower_local_var(node);
        } else if kind == ks.enhanced_for_statement {
            self.lower_enhanced_for(node);
        } else if kind == ks.catch_clause {
            self.lower_catch(node);
        } else if kind == ks.resource {
            self.lower_resource(node);
        } else if kind == ks.instanceof_expression {
            self.lower_instanceof(node);
        } else if kind == ks.type_pattern || kind == ks.record_pattern {
            self.declare_pattern(node);
        } else if kind == ks.lambda_expression {
            self.lower_lambda(node);
        } else if kind == ks.assignment_expression {
            self.lower_assignment(node);
        } else if kind == ks.block
            || kind == ks.for_statement
            || kind == ks.switch_block
            || kind == ks.switch_block_statement_group
            || kind == ks.switch_rule
            || kind == ks.try_with_resources_statement
        {
            self.push_scope(node.span());
            self.walk_children_cursor(cursor);
            self.pop_scope();
        } else if kind == ks.class_declaration || kind == ks.record_declaration {
            self.lower_local_type(node, TypeKind::Class);
        } else if kind == ks.interface_declaration || kind == ks.annotation_type_declaration {
            self.lower_local_type(node, TypeKind::Interface);
        } else if kind == ks.enum_declaration {
            self.lower_local_type(node, TypeKind::Enum);
        } else {
            self.walk_children_cursor(cursor);
        }
    }

    /// Walks every named child of the node currently focused by `cursor`.
    fn walk_children_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
    }

    /// Walks every named child of `node`.
    pub(crate) fn walk_children(&mut self, node: AstNode<'_>) {
        let mut cursor = node.walk();
        self.walk_children_cursor(&mut cursor);
    }

    /// Opens a nested local scope.
    pub(crate) fn push_scope(&mut self, span: Span) {
        if let Some(call) = self.call.as_mut() {
            let locals = self.scope_pool.pop().unwrap_or_default();
            call.scopes.push(Scope { span, locals });
        }
    }

    /// Closes the innermost local scope.
    pub(crate) fn pop_scope(&mut self) {
        if let Some(call) = self.call.as_mut()
            && let Some(mut scope) = call.scopes.pop()
            && scope.locals.capacity() > 0
        {
            scope.locals.clear();
            self.scope_pool.push(scope.locals);
        }
    }

    /// Returns `true` if `name` is a local variable or parameter visible here.
    pub(crate) fn is_local(&self, name: &str) -> bool {
        self.call.as_ref().is_some_and(|call| {
            call.scopes
                .iter()
                .any(|scope| scope.locals.contains_key(name))
        }) || self.captured.iter().any(|locals| locals.contains_key(name))
    }

    /// Emits a call site in the current callable.
    pub(crate) fn emit_call(
        &mut self,
        callee: &str,
        qualifier: String,
        span: Span,
        args: Option<AstNode<'_>>,
    ) {
        if self.call.is_none() {
            return;
        }
        let arg_info = args.map(|list| {
            let types = self.infer_arg_types(list);
            let count = u32::try_from(types.len()).unwrap_or(u32::MAX);
            (count, types)
        });
        if let Some(call) = self.call.as_ref() {
            let mut site = CallSite::new(
                callee.to_owned(),
                Some(qualifier),
                Vec::new(),
                Some(call.idx),
                span,
            );
            if let Some((count, types)) = arg_info {
                site = site.with_arg_count(count);
                if types.iter().any(Option::is_some) {
                    site = site.with_arg_types(types);
                }
            }
            self.hir.calls.push(site);
        }
    }

    /// Infers the canonical Java type of each argument in an `argument_list` node.
    pub(crate) fn infer_arg_types(&mut self, list: AstNode<'_>) -> Vec<Option<String>> {
        let ks = kinds();
        let mut types = Vec::new();
        for_each_named_child(list, |arg| {
            if !ks.is_comment(arg.kind_id()) {
                types.push(self.infer_arg_type(arg));
            }
        });
        types
    }

    /// Infers the canonical Java type of a call-site argument expression, or `None` when
    /// the type cannot be determined safely without risking false overload elimination.
    pub(crate) fn infer_arg_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let raw = self.infer_arg_type_raw(expr)?;
        self.normalize_arg_type(raw)
    }

    /// Infers an un-normalized Java type string for `expr` before type-parameter erasure.
    fn infer_arg_type_raw(&mut self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind = expr.kind_id();
        if kind == ks.string_literal || kind == ks.text_block {
            Some(names::STRING.to_owned())
        } else if kind == ks.character_literal {
            Some("char".to_owned())
        } else if ks.is_int_literal(kind) {
            if self.text(expr).ends_with(['L', 'l']) {
                Some("long".to_owned())
            } else {
                Some("int".to_owned())
            }
        } else if ks.is_float_literal(kind) {
            if self.text(expr).ends_with(['F', 'f']) {
                Some("float".to_owned())
            } else {
                Some("double".to_owned())
            }
        } else if kind == ks.true_kw || kind == ks.false_kw || kind == ks.instanceof_expression {
            Some("boolean".to_owned())
        } else if kind == ks.null_literal {
            Some("<null>".to_owned())
        } else if kind == ks.class_literal {
            Some(names::CLASS.to_owned())
        } else if kind == ks.this_kw {
            self.frames.last().map(|frame| frame.key.clone())
        } else if kind == ks.cast_expression || kind == ks.object_creation_expression {
            let ty_node = expr.child_by_field_id(fs.type_)?;
            Some(self.type_str(ty_node))
        } else if kind == ks.array_creation_expression {
            self.infer_array_creation_type(expr)
        } else if kind == ks.identifier {
            self.infer_ident_arg_type(self.text(expr))
        } else if kind == ks.field_access {
            self.infer_field_access_type(expr)
        } else if kind == ks.method_invocation {
            self.declared_type_of(expr).map(Cow::into_owned)
        } else if kind == ks.array_access {
            let array = expr.child_by_field_id(fs.array)?;
            let array_ty = self.infer_arg_type(array)?;
            array_ty.strip_suffix("[]").map(str::to_owned)
        } else if kind == ks.parenthesized_expression || kind == ks.update_expression {
            self.infer_arg_type(expr.named_child(0)?)
        } else if kind == ks.unary_expression {
            self.infer_unary_type(expr)
        } else if kind == ks.binary_expression {
            self.infer_binary_type(expr)
        } else if kind == ks.ternary_expression {
            self.infer_ternary_type(expr)
        } else {
            None
        }
    }

    /// Infers the type of a bare identifier argument (local, parameter, field, or enclosing
    /// enum constant).
    fn infer_ident_arg_type(&self, name: &str) -> Option<String> {
        if let Some(ty) = self.declared_name_type(name) {
            return Some(ty);
        }
        for frame in self.frames.iter().rev() {
            if frame.members.enum_constants.contains(name) && !frame.field_types.contains_key(name)
            {
                return Some(frame.key.clone());
            }
            if frame.members.fields.contains(name) || frame.super_key != names::OBJECT {
                break;
            }
        }
        None
    }

    /// Infers the type of a `field_access` argument (`this.field`, `Outer.this`, `arr.length`,
    /// or `LocalEnum.CONST`).
    fn infer_field_access_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let (object_node, field_node) = two_fields(expr, fs.object, fs.field);
        let object = object_node?;
        let field = field_node?;
        if field.kind_id() == ks.this_kw {
            return self.type_path(object);
        }
        let field_name = self.text(field);
        if object.kind_id() == ks.this_kw {
            return self.frames.last()?.field_types.get(field_name).cloned();
        }
        if field_name == "length"
            && self
                .infer_arg_type(object)
                .is_some_and(|obj_ty| obj_ty.ends_with("[]"))
        {
            return Some("int".to_owned());
        }
        let owner = self.type_path(object)?;
        self.declared
            .get(&owner)
            .is_some_and(|members| members.enum_constants.contains(field_name))
            .then_some(owner)
    }

    /// Infers the array type of `new Elem[n]...` or `new Elem[] { ... }`.
    fn infer_array_creation_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let type_field = fields().type_;
        let mut elem_node = None;
        let mut depth = 0_usize;
        let mut cursor = expr.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                if raw.is_named() {
                    let child = AstNode::new(raw);
                    let fid = cursor.field_id().map_or(0, NonZeroU16::get);
                    let kind = child.kind_id();
                    if fid == type_field && elem_node.is_none() {
                        elem_node = Some(child);
                    } else if kind == ks.dimensions_expr {
                        depth = depth.saturating_add(1);
                    } else if kind == ks.dimensions {
                        let count = self.text(child).matches('[').count().max(1);
                        depth = depth.saturating_add(count);
                    } else {
                        // Array initializer or other child.
                    }
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        let elem = self.type_str(elem_node?);
        Some(format!("{elem}{}", "[]".repeat(depth.max(1))))
    }

    /// Infers the type of a `unary_expression` (`!x`, `+x`, `-x`, `~x`).
    fn infer_unary_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let (op_node, operand_node) = two_fields(expr, fs.operator, fs.operand);
        let operator = self.text(op_node?);
        if operator == "!" {
            return Some("boolean".to_owned());
        }
        let operand_ty = self.infer_arg_type(operand_node?)?;
        match operator {
            "+" | "-" if is_numeric_primitive(&operand_ty) => {
                Some(unary_numeric_promote(&operand_ty).to_owned())
            }
            "~" if is_integral_primitive(&operand_ty) => {
                Some(unary_numeric_promote(&operand_ty).to_owned())
            }
            _ => None,
        }
    }

    /// Infers the type of a `binary_expression` (comparisons, logical ops, string `+`,
    /// shifts, and primitive arithmetic/bitwise ops).
    fn infer_binary_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let (left_opt, op_opt, right_opt) = three_fields(expr, fs.left, fs.operator, fs.right);
        let operator = self.text(op_opt?);
        if matches!(
            operator,
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"
        ) {
            return Some("boolean".to_owned());
        }
        let left_node = left_opt?;
        let right_node = right_opt?;
        let left_ty = self.infer_arg_type(left_node);
        if matches!(operator, "<<" | ">>" | ">>>") {
            let lhs = left_ty?;
            return is_integral_primitive(&lhs).then(|| unary_numeric_promote(&lhs).to_owned());
        }
        let right_ty = self.infer_arg_type(right_node);
        if operator == "+"
            && (left_ty.as_deref() == Some(names::STRING)
                || right_ty.as_deref() == Some(names::STRING))
        {
            return Some(names::STRING.to_owned());
        }
        let (lhs, rhs) = (left_ty?, right_ty?);
        if matches!(operator, "&" | "|" | "^") && lhs == "boolean" && rhs == "boolean" {
            return Some("boolean".to_owned());
        }
        if matches!(operator, "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^") {
            return binary_numeric_promote(&lhs, &rhs).map(str::to_owned);
        }
        None
    }

    /// Infers the type of a `ternary_expression` when both arms agree (or one arm is `null`
    /// and the other is a reference type).
    fn infer_ternary_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let (cons_opt, alt_opt) = two_fields(expr, fs.consequence, fs.alternative);
        let cons_ty = self.infer_arg_type(cons_opt?)?;
        let alt_ty = self.infer_arg_type(alt_opt?)?;
        if cons_ty == alt_ty {
            Some(cons_ty)
        } else if cons_ty == "<null>" && !is_primitive_type(&alt_ty) {
            Some(alt_ty)
        } else if alt_ty == "<null>" && !is_primitive_type(&cons_ty) {
            Some(cons_ty)
        } else {
            None
        }
    }

    /// Normalizes an inferred argument type: erases bounded type parameters and drops
    /// unbounded type parameters and union types so overload narrowing stays sound.
    fn normalize_arg_type(&self, ty: String) -> Option<String> {
        if ty == "<null>" {
            return Some(ty);
        }
        if ty.contains('|') {
            return None;
        }
        let mut base = ty.as_str();
        let mut dims = 0_usize;
        while let Some(stripped) = base.strip_suffix("[]") {
            base = stripped;
            dims = dims.saturating_add(1);
        }
        if dims == 0 {
            let erased = self.erase_type_param(ty);
            let raw_name = names::strip_generics_str(&erased);
            return (!self.is_type_param(raw_name)).then_some(erased);
        }
        if let Some(bound) = self.erase_type_param_ref(base) {
            let raw_name = names::strip_generics_str(bound);
            return (!self.is_type_param(raw_name))
                .then(|| format!("{bound}{}", "[]".repeat(dims)));
        }
        let raw_name = names::strip_generics_str(base);
        (!self.is_type_param(raw_name)).then_some(ty)
    }

    /// Returns a type key usable as a chain root, emitting its self-typed shadow binding.
    ///
    /// The binding makes the key resolve through its own type even when a synthetic alias
    /// import of the same name exists (which would otherwise classify it as external).
    pub(crate) fn type_root(&mut self, key: &str) -> String {
        let root = names::strip_generics_str(key);
        self.use_key(root);
        if let Some(call) = self.call.as_mut()
            && !call.shadowed.contains(root)
        {
            let owned = root.to_owned();
            let _inserted = call.shadowed.insert(owned.clone());
            self.hir.bindings.push(Binding::new(
                owned.clone(),
                BindingSource::ExplicitType {
                    type_name: owned.clone(),
                },
                Some(call.idx),
                call.span,
                call.span,
            ));
            return owned;
        }
        root.to_owned()
    }

    /// Returns the key of the innermost class's superclass.
    pub(crate) fn super_key(&self) -> String {
        self.frames
            .last()
            .map_or_else(|| names::OBJECT.to_owned(), |frame| frame.super_key.clone())
    }

    /// Returns the raw text of an expression with whitespace removed (unresolvable receivers).
    pub(crate) fn raw(&self, node: AstNode<'_>) -> String {
        self.text(node).split_whitespace().collect()
    }

    /// Lowers a receiver expression into a resolvable chain (`this.store.get()`, `a/b/Foo.of()`).
    ///
    /// Returns `None` for expressions whose type cannot be expressed as a chain.
    pub(crate) fn lower_expr(&mut self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.identifier {
            let name = self.text(node);
            Some(self.lower_ident(name))
        } else if kind == ks.this_kw {
            Some("this".to_owned())
        } else if kind == ks.super_kw {
            let key = self.super_key();
            Some(self.type_root(&key))
        } else if kind == ks.field_access {
            let (object_opt, field_opt) = two_fields(node, fs.object, fs.field);
            let object = object_opt?;
            let field = field_opt?;
            let field_kind = field.kind_id();
            if field_kind == ks.this_kw {
                let key = self.type_path(object)?;
                Some(self.type_root(&key))
            } else if field_kind == ks.identifier {
                if let Some(key) = self.type_path(node) {
                    return Some(self.type_root(&key));
                }
                let base = self.lower_expr(object)?;
                Some(format!("{base}.{}", self.text(field)))
            } else {
                None
            }
        } else if kind == ks.method_invocation {
            let (object, name_opt, args) = three_fields(node, fs.object, fs.name, fs.arguments);
            let name = self.text(name_opt?);
            if let Some(obj) = object
                && is_accessor_method(name)
                && let Some(elem) = self.accessed_element_with(name, obj, args)
            {
                return Some(self.type_root(&elem));
            }
            let base = match object {
                Some(obj) => self.lower_expr(obj)?,
                None => self.bare_qualifier(name),
            };
            let call_type_args = self.method_call_type_args(node, args);
            if call_type_args.is_empty() {
                Some(format!("{base}.{name}()"))
            } else {
                Some(format!("{base}.{name}<{}>()", call_type_args.join(", ")))
            }
        } else if kind == ks.parenthesized_expression {
            self.lower_expr(node.named_child(0)?)
        } else if kind == ks.object_creation_expression || kind == ks.cast_expression {
            let ty = node.child_by_field_id(fs.type_)?;
            let key = self.type_str(ty);
            Some(self.type_root(&key))
        } else if kind == ks.string_literal || kind == ks.text_block {
            Some(self.type_root(names::STRING))
        } else if kind == ks.class_literal {
            Some(self.type_root(names::CLASS))
        } else if kind == ks.array_access {
            let array = self.lower_expr(node.child_by_field_id(fs.array)?)?;
            Some(format!("{array}[0]"))
        } else {
            None
        }
    }

    /// Lowers a bare identifier in expression position (local, field, or type name).
    pub(crate) fn lower_ident(&mut self, name: &str) -> String {
        if self.is_local(name) {
            return name.to_owned();
        }
        // An enum constant declared with a body is that body class's only instance, so
        // `NEGATIVE.load(key)` runs NEGATIVE's override rather than every constant's. Only
        // the expression is retyped: the constant's field keeps the enum type.
        if let Some(body) = self.lexical_constant_body(name) {
            return self.type_root(&body);
        }
        let field_owner = self
            .frames
            .iter()
            .rev()
            .enumerate()
            .find(|(_depth, frame)| frame.members.fields.contains(name))
            .map(|(depth, frame)| (depth, frame.key.clone()));
        if let Some((depth, owner)) = field_owner {
            if depth == 0 {
                return format!("this.{name}");
            }
            return format!("{}.{name}", self.type_root(&owner));
        }
        if let Some(owner) = self.static_members.get(name).cloned() {
            return format!("{}.{name}", self.type_root(&owner));
        }
        if self.is_type_like(name) {
            let key = self.resolve_simple(name);
            return self.type_root(&key);
        }
        if let Some(owner) = self.outer_field_owner(name) {
            return format!("{}.{name}", self.type_root(&owner));
        }
        format!("this.{name}")
    }

    /// Returns the nearest enclosing instance class that may inherit `name` when the
    /// innermost class cannot: every frame from the innermost up to it is an inner class
    /// with a JDK superclass (which cannot inherit a workspace field) and does not inherit
    /// `name` from a supertype declared in this file, while the enclosing class extends a
    /// non-JDK superclass or inherits `name` from a supertype declared in this file.
    fn outer_field_owner(&self, name: &str) -> Option<String> {
        for pair in self.frames.windows(2).rev() {
            let [enclosing, nested] = pair else {
                break;
            };
            if !nested.inner
                || !names::is_jdk(&nested.super_key)
                || self.inherits_field(&nested.key, name)
            {
                break;
            }
            if !names::is_jdk(&enclosing.super_key) || self.inherits_field(&enclosing.key, name) {
                return Some(enclosing.key.clone());
            }
        }
        None
    }

    /// Whether class `key` inherits a field named `name` from a supertype declared in this file.
    fn inherits_field(&self, key: &str, name: &str) -> bool {
        let Some(initial_bases) = self.supers.get(key) else {
            return false;
        };
        if initial_bases.is_empty() {
            return false;
        }
        let mut seen: FxHashSet<&str> = FxHashSet::default();
        let mut pending: Vec<&str> = vec![key];
        while let Some(current) = pending.pop() {
            for base in self.supers.get(current).into_iter().flatten() {
                if !seen.insert(base.as_str()) {
                    continue;
                }
                if let Some(members) = self.declared.get(base) {
                    if members.fields.contains(name) {
                        return true;
                    }
                    pending.push(base);
                }
            }
        }
        false
    }

    /// Returns the type key denoted by a type-name expression (`Foo`, `Outer.Inner`, `a.b.Foo`).
    pub(crate) fn type_path(&mut self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.identifier || kind == ks.type_identifier {
            let name = self.text(node);
            let is_value = self.is_local(name)
                || self
                    .frames
                    .iter()
                    .any(|frame| frame.members.fields.contains(name))
                || self.static_members.contains_key(name);
            (!is_value && self.is_type_like(name)).then(|| self.resolve_simple(name))
        } else if kind == ks.field_access {
            let (object_opt, field_opt) = two_fields(node, fs.object, fs.field);
            let object = object_opt?;
            let field = field_opt?;
            let field_name = self.text(field);
            if field.kind_id() != ks.identifier
                || !field_name.starts_with(|ch: char| ch.is_ascii_uppercase())
                || !field_name.chars().any(char::is_lowercase)
            {
                return None;
            }
            if let Some(base) = self.type_path(object) {
                let is_field = self
                    .declared
                    .get(&base)
                    .is_some_and(|members| members.fields.contains(field_name));
                if is_field {
                    return None;
                }
                let key = format!("{base}${field_name}");
                self.use_key(&key);
                return Some(key);
            }
            let pkg = self.package_path(object)?;
            let key = format!("{pkg}/{field_name}");
            self.use_key(&key);
            Some(key)
        } else {
            None
        }
    }

    /// Returns the key-form package of a lowercase dotted expression (`com.google`).
    pub(crate) fn package_path(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.identifier {
            let name = self.text(node);
            let is_pkg = name.starts_with(|ch: char| ch.is_ascii_lowercase())
                && !self.is_local(name)
                && !self
                    .frames
                    .iter()
                    .any(|frame| frame.members.fields.contains(name));
            is_pkg.then(|| name.to_owned())
        } else if kind == ks.field_access {
            let (object_opt, field_opt) = two_fields(node, fs.object, fs.field);
            let field = self.text(field_opt?);
            if !field.starts_with(|ch: char| ch.is_ascii_lowercase()) {
                return None;
            }
            let base = self.package_path(object_opt?)?;
            Some(format!("{base}/{field}"))
        } else {
            None
        }
    }

    /// Returns the receiver of an unqualified call `name(...)`.
    ///
    /// The innermost lexically enclosing class declaring `name` wins; otherwise a static
    /// import; otherwise `this` (a method inherited from a supertype). A class that inherits
    /// `name` from a supertype this file shows declaring it (or from `java.lang.Object`)
    /// holds it as a member too, so a class enclosing it, or a static import, never does
    /// (JLS 15.12.1).
    pub(crate) fn bare_qualifier(&mut self, name: &str) -> String {
        let owner = self
            .frames
            .iter()
            .rev()
            .enumerate()
            .find(|(_depth, frame)| frame.members.methods.contains(name))
            .map(|(depth, frame)| (depth, frame.key.clone()));
        let inherited_within = |depth: usize| {
            self.frames
                .iter()
                .rev()
                .take(depth)
                .any(|frame| self.inherits_method(&frame.key, name))
        };
        if let Some((depth, key)) = owner {
            if depth == 0 || inherited_within(depth) {
                return "this".to_owned();
            }
            return self.type_root(&key);
        }
        if inherited_within(self.frames.len()) {
            return "this".to_owned();
        }
        if let Some(key) = self.static_members.get(name).cloned() {
            return self.type_root(&key);
        }
        if let Some(key) = self.static_globs.first().cloned()
            && self.super_key() == names::OBJECT
        {
            return self.type_root(&key);
        }
        "this".to_owned()
    }

    /// Whether class `key` inherits a method named `name`: from `java.lang.Object`, or from a
    /// supertype declared in this file that declares or inherits it. A supertype declared in
    /// another file is not looked into, so `false` does not rule the method out.
    pub(crate) fn inherits_method(&self, key: &str, name: &str) -> bool {
        if names::OBJECT_METHODS.contains(&name) {
            return true;
        }
        let Some(initial_bases) = self.supers.get(key) else {
            return false;
        };
        if initial_bases.is_empty() {
            return false;
        }
        let mut seen: FxHashSet<&str> = FxHashSet::default();
        let mut pending: Vec<&str> = vec![key];
        while let Some(current) = pending.pop() {
            for base in self.supers.get(current).into_iter().flatten() {
                if !seen.insert(base.as_str()) {
                    continue;
                }
                if let Some(members) = self.declared.get(base) {
                    if members.methods.contains(name) {
                        return true;
                    }
                    pending.push(base);
                }
            }
        }
        false
    }

    /// Emits a call site for `recv.name(...)` or `name(...)` and walks its receiver and arguments.
    pub(crate) fn lower_invocation(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (object, name_opt, args) = three_fields(node, fs.object, fs.name, fs.arguments);
        let Some(name_node) = name_opt else {
            if let Some(obj) = object
                && !ks.is_walk_leaf(obj.kind_id())
            {
                self.walk(obj);
            }
            if let Some(arg_list) = args {
                self.walk(arg_list);
            }
            return;
        };
        // A qualified record pattern (`case Outer.Rec(String s) ->`) parses as an invocation
        // whose arguments are declarations, which the grammar marks as errors.
        if let Some(arg_list) = args
            && arg_list.has_error()
        {
            self.declare_qualified_record_pattern(arg_list);
            if let Some(obj) = object
                && !ks.is_walk_leaf(obj.kind_id())
            {
                self.walk(obj);
            }
            self.walk(arg_list);
            return;
        }
        let name = self.text(name_node);
        // `super.m()` and `Iface.super.m()` name the inherited method statically.
        let non_virtual = object.is_some_and(|obj| {
            let kind = obj.kind_id();
            kind == ks.super_kw
                || (kind == ks.field_access
                    && obj
                        .child_by_field_id(fs.field)
                        .is_some_and(|field| field.kind_id() == ks.super_kw))
        });
        let qualifier = match object {
            Some(obj) => self.lower_expr(obj).unwrap_or_else(|| self.raw(obj)),
            None => self.bare_qualifier(name),
        };
        // A bare call left on `this` may run a method an enclosing instance's class inherits.
        let mut outer = Vec::new();
        if object.is_none() && qualifier == "this" {
            for pair in self.frames.windows(2).rev() {
                if let [enclosing, nested] = pair
                    && nested.inner
                {
                    outer.push(names::strip_generics(&enclosing.key));
                } else {
                    break;
                }
            }
        }
        let span = node.span();
        let first = self.hir.calls.len();
        self.emit_call(name, qualifier, span, args);
        let has_args = args.is_some_and(|arg_list| arg_list.named_child(0).is_some());
        let mut may_have_lambda = has_args;
        if let Some(site) = self.hir.calls.get_mut(first) {
            site.non_virtual |= non_virtual;
            site.outer_receivers = outer;
            if has_args && let Some(arg_list) = args {
                may_have_lambda = self.record_lambda_args(span, arg_list);
            }
        }
        if may_have_lambda && let (Some(obj), Some(arg_list)) = (object, args) {
            self.hint_lambda_args_parts(name, obj, arg_list);
        }
        if let Some(obj) = object
            && !ks.is_walk_leaf(obj.kind_id())
        {
            self.walk(obj);
        }
        if has_args && let Some(arg_list) = args {
            self.walk(arg_list);
        }
    }

    /// Records each lambda among the arguments `args` of the call site at `call`, returning
    /// `true` if at least one lambda argument was found.
    fn record_lambda_args(&mut self, call: Span, args: AstNode<'_>) -> bool {
        let ks = kinds();
        let mut arg_index = 0_u32;
        let mut has_lambda = false;
        for_each_named_child(args, |arg| {
            let kind = arg.kind_id();
            if kind == ks.comment {
                return;
            }
            if kind == ks.lambda_expression {
                has_lambda = true;
                let _previous = self
                    .lambda_sites
                    .insert(arg.start_byte(), LambdaSite::Arg { call, arg_index });
            }
            arg_index = arg_index.saturating_add(1);
        });
        has_lambda
    }

    /// Records the parameter types of a lambda initializing (or assigned to) a value of a
    /// JDK functional interface type: `Function<A, B> f = a -> ..` types `a` as `A`. Any
    /// other declared type is left to the core. A conditional's arms are each the value.
    pub(crate) fn hint_lambda_target(&mut self, ty: &str, value: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let kind = value.kind_id();
        if kind == ks.lambda_expression {
            let start = value.start_byte();
            if let Some(types) = functional_params(ty) {
                let _previous = self.lambda_hints.insert(start, types);
            } else if ty
                .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
                .any(|word| self.is_type_param(word))
            {
                // A type parameter in scope is picked by the use site: no type.
            } else {
                let _previous = self
                    .lambda_sites
                    .insert(start, LambdaSite::Declared(ty.to_owned()));
            }
        } else if kind == ks.parenthesized_expression {
            if let Some(inner) = value.named_child(0) {
                self.hint_lambda_target(ty, inner);
            }
        } else if kind == ks.ternary_expression {
            let (cons, alt) = two_fields(value, fs.consequence, fs.alternative);
            if let Some(arm) = cons {
                self.hint_lambda_target(ty, arm);
            }
            if let Some(arm) = alt {
                self.hint_lambda_target(ty, arm);
            }
        } else {
            // Other expressions are not lambdas.
        }
    }

    /// Lowers `target = value`: hints lambda parameter types from a lexically visible target
    /// type, then walks `left` and `right`.
    fn lower_assignment(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (left, operator, right) = three_fields(node, fs.left, fs.operator, fs.right);
        if let (Some(lhs), Some(op), Some(rhs)) = (left, operator, right)
            && self.text(op) == "="
        {
            let right_kind = rhs.kind_id();
            if (right_kind == ks.lambda_expression
                || right_kind == ks.parenthesized_expression
                || right_kind == ks.ternary_expression)
                && let Some(ty) = self.declared_type_of(lhs).map(Cow::into_owned)
            {
                self.hint_lambda_target(&ty, rhs);
            }
        }
        if let Some(lhs) = left
            && !ks.is_walk_leaf(lhs.kind_id())
        {
            self.walk(lhs);
        }
        if let Some(rhs) = right
            && !ks.is_walk_leaf(rhs.kind_id())
        {
            self.walk(rhs);
        }
    }

    /// Records the parameter types of a lambda passed to a library method whose lambda
    /// parameters are the receiver's elements: `items.forEach(x -> ..)`, `map.forEach((k, v)
    /// -> ..)`, `items.stream().filter(x -> ..)`, `opt.ifPresent(x -> ..)`, and the trailing
    /// remapping lambda of `map.compute(k, (k, v) -> ..)` and its siblings.
    ///
    /// Only receivers whose declared type is visible here (a typed local, parameter, or field
    /// of an enclosing class) are used, so the element type is exact.
    fn hint_lambda_args_parts(&mut self, name: &str, object: AstNode<'_>, args: AstNode<'_>) {
        let arg_count = args.named_child_count();
        let Some(lambda) = arg_count
            .checked_sub(1)
            .and_then(|last| args.named_child(last))
            .filter(|arg| arg.kind_id() == kinds().lambda_expression)
        else {
            return;
        };
        let hint = if arg_count == 1
            && STREAM_CONSUMERS.contains(&name)
            && let Some((source, from_array)) = self.stream_source(object)
        {
            let ty = self.declared_type_of(source);
            if from_array {
                let resolved = ty.as_deref().and_then(|array| {
                    let elem = array.strip_suffix("[]")?;
                    let bare = names::strip_generics_str(elem);
                    // Primitive arrays stream as `IntStream` or a one-element `Stream<int[]>`.
                    (bare.contains('/') && !self.is_type_param(bare)).then(|| vec![elem.to_owned()])
                });
                if resolved.is_none()
                    && ty.is_none()
                    && let Some(expr) = self.lower_expr(source)
                {
                    let _previous = self.lambda_sites.insert(
                        lambda.start_byte(),
                        LambdaSite::InferredElement(format!("{expr}[0]")),
                    );
                }
                resolved
            } else {
                ty.as_deref()
                    .and_then(element_types)
                    .and_then(|elems| match elems {
                        Elements::Single(elem) => Some(vec![elem.to_owned()]),
                        Elements::Pair(..) | Elements::Optional(_) | Elements::Holder(_) => None,
                    })
            }
        } else {
            self.declared_type_of(object)
                .as_deref()
                .and_then(element_types)
                .and_then(|elems| match (elems, name, arg_count) {
                    (Elements::Single(elem), "forEach" | "removeIf", 1)
                    | (Elements::Optional(elem), "ifPresent" | "map" | "filter" | "flatMap", 1) => {
                        Some(vec![elem.to_owned()])
                    }
                    (Elements::Pair(key, value), "forEach" | "replaceAll", 1)
                    | (Elements::Pair(key, value), "compute" | "computeIfPresent", 2) => {
                        Some(vec![key.to_owned(), value.to_owned()])
                    }
                    (Elements::Pair(key, _), "computeIfAbsent", 2) => Some(vec![key.to_owned()]),
                    (Elements::Pair(_, value), "merge", 3) => {
                        let owned = value.to_owned();
                        Some(vec![owned.clone(), owned])
                    }
                    _ => None,
                })
        };
        if let Some(types) = hint {
            let _previous = self.lambda_hints.insert(lambda.start_byte(), types);
        }
    }

    /// Returns the collection a stream pipeline stage reads from: `items` for
    /// `items.stream().filter(..).sorted()`, through element-preserving stages only, and
    /// whether it is an array streamed by `Stream.of(array)` or `Arrays.stream(array)`.
    pub(crate) fn stream_source<'tree>(
        &self,
        mut node: AstNode<'tree>,
    ) -> Option<(AstNode<'tree>, bool)> {
        let method_invocation_kind = kinds().method_invocation;
        let fs = fields();
        loop {
            if node.kind_id() != method_invocation_kind {
                return None;
            }
            let (object_opt, name_opt, stage_args_opt) =
                three_fields(node, fs.object, fs.name, fs.arguments);
            let name = self.text(name_opt?);
            let object = object_opt?;
            let stage_args = stage_args_opt?;
            let arg_len = stage_args.named_child_count();
            let array_stream = match name {
                "of" => arg_len == 1 && self.names_jdk_type(object, STREAM),
                "stream" => {
                    matches!(arg_len, 1 | 3) && self.names_jdk_type(object, "java/util/Arrays")
                }
                _ => false,
            };
            if array_stream {
                return Some((stage_args.named_child(0)?, true));
            }
            if matches!(name, "stream" | "parallelStream") {
                return (arg_len == 0).then_some((object, false));
            }
            if !STREAM_PRESERVING.contains(&name) {
                return None;
            }
            node = object;
        }
    }

    /// Returns `true` if `node` is a type name denoting the JDK type `key`: its simple name
    /// imported (or in an imported JDK package) and not a declared type or a variable, or
    /// its fully qualified name.
    fn names_jdk_type(&self, node: AstNode<'_>, key: &str) -> bool {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.identifier {
            let name = self.text(node);
            let simple = key.rsplit('/').next().unwrap_or(key);
            name == simple
                && self.declared_key(name).is_none()
                && self.declared_name_type_ref(name).is_none()
                && !self.is_local(name)
                && self.imports.get(name).map_or_else(
                    || {
                        self.jdk_glob_package(name)
                            .is_some_and(|pkg| names::fqn_to_key(&format!("{pkg}.{name}")) == key)
                    },
                    |import| import == key,
                )
        } else if kind == ks.field_access || kind == ks.scoped_identifier {
            let mut segs = Vec::new();
            dotted_segments(self.source, node, &mut segs)
                && names::fqn_to_key(&segs.join(".")) == key
        } else {
            false
        }
    }

    /// Returns the declared type of a receiver expression when it is lexically visible: a
    /// typed local or parameter, a field of an enclosing class, or a map's `keySet()` /
    /// `values()` view.
    pub(crate) fn declared_type_of(&self, node: AstNode<'_>) -> Option<Cow<'_, str>> {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        if kind == ks.identifier {
            self.declared_name_type_ref(self.text(node))
                .map(Cow::Borrowed)
        } else if kind == ks.parenthesized_expression {
            self.declared_type_of(node.named_child(0)?)
        } else if kind == ks.field_access {
            let (object_opt, field_opt) = two_fields(node, fs.object, fs.field);
            let obj = object_opt?;
            let field = self.text(field_opt?);
            let obj_kind = obj.kind_id();
            if obj_kind == ks.this_kw {
                self.frames
                    .last()?
                    .field_types
                    .get(field)
                    .map(|ty| Cow::Borrowed(ty.as_str()))
            } else if obj_kind == ks.identifier {
                let obj_name = self.text(obj);
                self.frames
                    .iter()
                    .rev()
                    .find(|frame| simple_name(&frame.key) == obj_name)
                    .and_then(|frame| frame.field_types.get(field))
                    .map(|ty| Cow::Borrowed(ty.as_str()))
            } else {
                None
            }
        } else if kind == ks.method_invocation {
            let (object_opt, name_opt, args_opt) =
                three_fields(node, fs.object, fs.name, fs.arguments);
            let name = self.text(name_opt?);
            if is_accessor_method(name) {
                return self
                    .accessed_element_with(name, object_opt?, args_opt)
                    .map(Cow::Owned);
            }
            if !matches!(name, "keySet" | "values") {
                return None;
            }
            let no_args = args_opt.is_some_and(|args| args.named_child(0).is_none());
            if !no_args {
                return None;
            }
            let obj_ty = self.declared_type_of(object_opt?)?;
            match (element_types(&obj_ty)?, name) {
                (Elements::Pair(key, _value), "keySet") => {
                    Some(Cow::Owned(format!("{SET}<{key}>")))
                }
                (Elements::Pair(_key, value), "values") => {
                    Some(Cow::Owned(format!("{COLLECTION}<{value}>")))
                }
                _ => None,
            }
        } else {
            None
        }
    }

    /// Returns the element type an accessor call on a declared library container yields:
    /// `list.get(i)`, `deque.peek()`, `map.get(k)`, `opt.orElse(x)`. Type parameters and
    /// lower-bounded wildcards yield nothing; `? extends X` yields `X`.
    fn accessed_element_with(
        &self,
        name: &str,
        object: AstNode<'_>,
        arg_list: Option<AstNode<'_>>,
    ) -> Option<String> {
        let argc = arg_list?.named_child_count();
        if !is_accessor_call(name, argc) {
            return None;
        }
        let ty = self.declared_type_of(object)?;
        let head = names::strip_generics_str(&ty);
        let elem = match (
            cursor_types(&ty).or_else(|| element_types(&ty))?,
            name,
            argc,
        ) {
            (Elements::Single(elem), "next" | "previous", 0) if ITERATORS.contains(&head) => elem,
            (Elements::Pair(elem, _), "getKey", 0) | (Elements::Pair(_, elem), "getValue", 0)
                if ENTRIES.contains(&head) =>
            {
                elem
            }
            (Elements::Holder(elem), "get", 0 | 2) if argc == 0 || FUTURES.contains(&head) => elem,
            (Elements::Holder(elem), "join", 0)
                if head == "java/util/concurrent/CompletableFuture" =>
            {
                elem
            }
            (Elements::Holder(elem), "getAndSet", 1)
                if head == "java/util/concurrent/atomic/AtomicReference" =>
            {
                elem
            }
            (Elements::Single(elem), "get", 1) if LISTS.contains(&head) => elem,
            (
                Elements::Single(elem),
                "getFirst" | "getLast" | "removeFirst" | "removeLast" | "peek" | "poll" | "pop"
                | "element" | "first" | "last" | "pollFirst" | "pollLast" | "peekFirst"
                | "peekLast",
                0,
            )
            | (Elements::Pair(_, elem), "get", 1)
            | (
                Elements::Pair(_, elem),
                "getOrDefault" | "compute" | "computeIfAbsent" | "computeIfPresent",
                2,
            )
            | (Elements::Pair(_, elem), "merge", 3)
            | (Elements::Pair(elem, _), "firstKey" | "lastKey", 0)
            | (Elements::Optional(elem), "get" | "orElseThrow", 0)
            | (Elements::Optional(elem), "orElse" | "orElseThrow", 1) => elem,
            _ => return None,
        };
        let bound = elem.strip_prefix("? extends ").unwrap_or(elem);
        let bare = names::strip_generics_str(bound);
        (!bound.starts_with('?') && !self.is_type_param(bare) && !bare.ends_with("[]"))
            .then(|| bound.to_owned())
    }

    /// Borrowed version of [`Self::declared_name_type`].
    pub(crate) fn declared_name_type_ref(&self, name: &str) -> Option<&str> {
        // `(decided, type)`: a frame decides when it declares the name or may inherit it.
        fn in_frame<'frame>(frame: &'frame Frame, name: &str) -> (bool, Option<&'frame str>) {
            if let Some(ty) = frame.field_types.get(name) {
                return (true, Some(ty.as_str()));
            }
            let decided = frame.members.fields.contains(name) || frame.super_key != names::OBJECT;
            (decided, None)
        }
        if let Some(call) = self.call.as_ref() {
            for scope in call.scopes.iter().rev() {
                if let Some(ty) = scope.locals.get(name) {
                    return ty.as_deref();
                }
            }
        }
        let (innermost, outer) = self.frames.split_last()?;
        if let (true, found) = in_frame(innermost, name) {
            return found;
        }
        for locals in self.captured.iter().rev() {
            if let Some(ty) = locals.get(name) {
                return ty.as_deref();
            }
        }
        for frame in outer.iter().rev() {
            if let (true, found) = in_frame(frame, name) {
                return found;
            }
        }
        None
    }

    /// Returns the declared type of a bare name: a local of the current callable, a field of
    /// the innermost class, a captured local, or a field of an outer class. Stops at a class
    /// with a non-`Object` superclass, whose inherited fields are not visible here.
    pub(crate) fn declared_name_type(&self, name: &str) -> Option<String> {
        self.declared_name_type_ref(name).map(str::to_owned)
    }

    /// The body class of each enum constant declared with a body in an enum `body`, keyed
    /// as `lower_anonymous` keys it when no nested type of the enum takes the constant's name.
    pub(crate) fn constant_bodies(&self, body: AstNode<'_>) -> FxHashMap<String, String> {
        let ks = kinds();
        let fs = fields();
        let mut out = FxHashMap::default();
        let Some(enum_key) = self.frames.last().map(|frame| frame.key.as_str()) else {
            return out;
        };
        for_each_named_child(body, |constant| {
            if constant.kind_id() == ks.enum_constant {
                let (name_opt, body_opt) = two_fields(constant, fs.name, fs.body);
                if body_opt.is_some()
                    && let Some(name_node) = name_opt
                {
                    let name = self.text(name_node);
                    let key = format!("{enum_key}${name}");
                    if !self.declared.contains_key(&key) {
                        let _previous = out.insert(name.to_owned(), key);
                    }
                }
            }
        });
        out
    }

    /// The body class of the enum constant a simple `name` refers to from the innermost
    /// class, or `None` when a nearer field or a hidden inherited one may take the name.
    fn lexical_constant_body(&self, name: &str) -> Option<String> {
        if self
            .frames
            .iter()
            .all(|frame| frame.constant_bodies.is_empty())
        {
            return None;
        }
        for frame in self.frames.iter().rev() {
            if let Some(ty) = frame.constant_bodies.get(name) {
                return Some(ty.clone());
            }
            // A constant body extends its enum, whose fields its enclosing frame declares.
            let extends_enclosing = self
                .frames
                .iter()
                .any(|outer_frame| outer_frame.key == frame.super_key);
            if frame.members.fields.contains(name)
                || frame.super_key != names::OBJECT && !extends_enclosing
            {
                return None;
            }
        }
        None
    }

    /// Returns the declared type of every field declared directly in a class body.
    pub(crate) fn field_types(&mut self, body: AstNode<'_>) -> FxHashMap<String, String> {
        let ks = kinds();
        let fs = fields();
        let mut out = FxHashMap::default();
        for_each_named_child(body, |member| {
            let kind = member.kind_id();
            if kind == ks.field_declaration || kind == ks.constant_declaration {
                let mut ty_str: Option<String> = None;
                let mut cursor = member.walk();
                if cursor.goto_first_child() {
                    loop {
                        let raw = cursor.node();
                        if raw.is_named() {
                            let child = AstNode::new(raw);
                            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
                            if fid == fs.type_ && ty_str.is_none() {
                                ty_str = Some(self.type_str(child));
                            } else if child.kind_id() == ks.variable_declarator
                                && let Some(resolved) = &ty_str
                            {
                                let (name_opt, dims_opt) =
                                    two_fields(child, fs.name, fs.dimensions);
                                if let Some(name) = name_opt {
                                    let full_ty = if dims_opt.is_some() {
                                        format!("{resolved}[]")
                                    } else {
                                        resolved.clone()
                                    };
                                    let _previous = out.insert(self.text(name).to_owned(), full_ty);
                                }
                            } else {
                                // Modifiers or comments.
                            }
                        }
                        if !cursor.goto_next_sibling() {
                            break;
                        }
                    }
                }
            } else if kind == ks.enum_body_declarations {
                out.extend(self.field_types(member));
            } else {
                // Methods, constructors, nested types, comments.
            }
        });
        out
    }

    /// Emits a constructor call for `new Foo(...)` and lowers anonymous class bodies.
    pub(crate) fn lower_creation(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let type_field = fields().type_;
        let mut ty_node = None;
        let mut body = None;
        let mut args = None;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                if raw.is_named() {
                    let child = AstNode::new(raw);
                    let fid = cursor.field_id().map_or(0, NonZeroU16::get);
                    let kind = child.kind_id();
                    if fid == type_field && ty_node.is_none() {
                        ty_node = Some(child);
                    } else if kind == ks.argument_list {
                        args = Some(child);
                    } else if kind == ks.class_body {
                        body = Some(child);
                    } else {
                        // Type arguments or qualifier.
                    }
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        let Some(ty) = ty_node else {
            self.walk_children(node);
            return;
        };
        let ty_str = self.type_str(ty);
        let has_args = args.is_some_and(|arg_list| arg_list.named_child(0).is_some());
        if has_args && let Some(arg_list) = args {
            self.walk(arg_list);
        }
        // An anonymous class passing arguments extends a class and invokes its constructor.
        // Without arguments the base may be an interface, which has no constructor: the
        // call is emitted for in-repo bases (core drops it for an in-repo interface).
        if body.is_none() || has_args {
            let root = self.type_root(&ty_str);
            let callee = simple_name(&root).to_owned();
            self.emit_call(&callee, root, node.span(), args);
        } else {
            let key = names::strip_generics_str(&ty_str);
            if self.may_be_repo_class(key) {
                self.emit_ctor_call(key, node.span(), 0);
            }
        }
        if let Some(class_body) = body {
            self.lower_anonymous(class_body, Some(ty_str), None);
        }
    }

    /// Emits the target of `this(...)` or `super(...)` in a constructor.
    pub(crate) fn lower_explicit_ctor(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (ctor_opt, args) = two_fields(node, fs.constructor, fs.arguments);
        let Some(ctor) = ctor_opt else {
            return;
        };
        let ctor_kind = ctor.kind_id();
        let (qualifier, owner) = if ctor_kind == ks.this_kw {
            let Some(frame) = self.frames.last() else {
                return;
            };
            ("this".to_owned(), frame.key.clone())
        } else if ctor_kind == ks.super_kw {
            let key = self.super_key();
            (self.type_root(&key), key)
        } else {
            return;
        };
        self.emit_call(simple_name(&owner), qualifier, node.span(), args);
    }

    /// Emits the superclass no-arg constructor call that a constructor without an explicit
    /// `this(...)` or `super(...)` makes implicitly.
    ///
    /// JDK superclasses (`Object`, `Enum`, `Record`, `RuntimeException`, ...) are skipped:
    /// their constructors are external and the call says nothing about the repository.
    pub(crate) fn emit_implicit_super(&mut self, span: Span) {
        let key = self.super_key();
        if !names::is_jdk(&key) {
            self.emit_ctor_call(&key, span, 0);
        }
    }

    /// Emits a call to the constructor of `key` taking `count` arguments.
    pub(crate) fn emit_ctor_call(&mut self, key: &str, span: Span, count: u32) {
        let root = self.type_root(key);
        let callee = simple_name(&root).to_owned();
        if let Some(call) = self.call.as_ref() {
            self.hir.calls.push(
                CallSite::new(callee, Some(root), Vec::new(), Some(call.idx), span)
                    .with_arg_count(count),
            );
        }
    }

    /// Emits the target of a method reference (`Foo::bar`, `this::bar`, `Foo::new`).
    pub(crate) fn lower_method_ref(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let count = node.named_child_count();
        let Some(first) = node.named_child(0) else {
            return;
        };
        let first_kind = first.kind_id();
        if first_kind == ks.array_type {
            return;
        }
        let is_type = first_kind == ks.type_identifier
            || first_kind == ks.scoped_type_identifier
            || first_kind == ks.generic_type;
        if count == 1 {
            let key = if is_type {
                self.type_str(first)
            } else if let Some(key) = self.type_path(first) {
                key
            } else {
                return;
            };
            let root = self.type_root(&key);
            let callee = simple_name(&root).to_owned();
            self.emit_call(&callee, root, node.span(), None);
            return;
        }
        let Some(method) = node.named_child(count.saturating_sub(1)) else {
            return;
        };
        if method.kind_id() != ks.identifier {
            return;
        }
        let qualifier = if is_type {
            let key = self.type_str(first);
            self.type_root(&key)
        } else {
            self.lower_expr(first).unwrap_or_else(|| self.raw(first))
        };
        let name = self.text(method);
        self.emit_call(name, qualifier, node.span(), None);
    }

    /// Declares the variables of a `local_variable_declaration`.
    pub(crate) fn lower_local_var(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let type_field = fields().type_;
        let mut declared: Option<String> = None;
        let mut cursor = node.walk();
        if !cursor.goto_first_child() {
            return;
        }
        loop {
            let raw = cursor.node();
            if raw.is_named() {
                let child = AstNode::new(raw);
                let fid = cursor.field_id().map_or(0, NonZeroU16::get);
                if fid == type_field {
                    if self.text(child) != "var" {
                        declared = Some(self.type_str(child));
                    }
                } else if child.kind_id() == ks.variable_declarator {
                    let parts = var_declarator_parts(child);
                    if let Some(val) = parts.value {
                        let val_kind = val.kind_id();
                        if !ks.is_walk_leaf(val_kind) {
                            if let Some(ty) = declared.as_deref()
                                && (val_kind == ks.lambda_expression
                                    || val_kind == ks.parenthesized_expression
                                    || val_kind == ks.ternary_expression)
                            {
                                self.hint_lambda_target(ty, val);
                            }
                            self.walk(val);
                        }
                    }
                    if let Some(name_node) = parts.name {
                        let name = self.text(name_node).to_owned();
                        if let Some(ty) = declared.as_ref() {
                            let full_ty = if parts.has_dimensions {
                                format!("{ty}[]")
                            } else {
                                ty.clone()
                            };
                            self.declare_local(name, Some(full_ty), child.span());
                        } else {
                            let source = parts.value.and_then(|val| self.value_source(val));
                            self.declare_local_source(name, source, child.span());
                        }
                    }
                } else {
                    // Modifiers or comments.
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }

    /// Returns the binding source for a `var` initializer, if its type is expressible.
    pub(crate) fn value_source(&mut self, value: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let kind = value.kind_id();
        if kind == ks.lambda_expression || kind == ks.method_reference {
            return None;
        }
        self.lower_expr(value)
            .map(|expr| BindingSource::FieldAccess { expr })
    }

    /// Declares the loop variable of an enhanced `for` and walks the loop.
    pub(crate) fn lower_enhanced_for(&mut self, node: AstNode<'_>) {
        let parts = enhanced_for_parts(node);
        if let Some(val) = parts.value
            && !kinds().is_walk_leaf(val.kind_id())
        {
            self.walk(val);
        }
        let span = node.span();
        self.push_scope(span);
        if let Some(name_node) = parts.name {
            let name = self.text(name_node).to_owned();
            // `var` element types need the collection's generic arguments, which the
            // index cannot unwrap for library collections; leave those untyped.
            let ty = match parts.ty {
                Some(ty) if self.text(ty) != "var" => Some(self.type_str(ty)),
                _ => parts
                    .value
                    .and_then(|val| self.declared_type_of(val))
                    .as_deref()
                    .and_then(element_types)
                    .and_then(|elems| match elems {
                        Elements::Single(elem) => Some(elem.to_owned()),
                        Elements::Pair(..) | Elements::Optional(_) | Elements::Holder(_) => None,
                    }),
            };
            self.declare_local(name, ty, span);
        }
        if let Some(body) = parts.body {
            self.walk(body);
        }
        self.pop_scope();
    }

    /// Declares a `catch` parameter and walks the handler.
    pub(crate) fn lower_catch(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let name_field = fields().name;
        self.push_scope(node.span());
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.catch_formal_parameter {
                let mut types = Vec::new();
                for_each_named_child(child, |part| {
                    if part.kind_id() == ks.catch_type {
                        for_each_named_child(part, |ty| types.push(ty));
                    }
                });
                let alternatives: Vec<String> = types.iter().map(|ty| self.type_str(*ty)).collect();
                // A multi-catch variable holds one of the listed alternatives. When all of
                // them are JDK types, the first one resolves shared `Throwable` members to
                // the same external declaration; otherwise emit a union (`A | B`) so every
                // workspace alternative participates.
                let all_jdk = alternatives.iter().all(|ty| names::is_jdk(ty));
                let ty = if alternatives.is_empty() {
                    None
                } else if alternatives.len() == 1 || all_jdk {
                    alternatives.into_iter().next()
                } else {
                    Some(alternatives.join(" | "))
                };
                if let Some(name_node) = child.child_by_field_id(name_field) {
                    let name = self.text(name_node).to_owned();
                    self.declare_local(name, ty, child.span());
                }
            } else {
                self.walk(child);
            }
        });
        self.pop_scope();
    }

    /// Declares a try-with-resources variable.
    pub(crate) fn lower_resource(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (ty_opt, name_opt, value) = three_fields(node, fs.type_, fs.name, fs.value);
        if let Some(val) = value {
            self.walk(val);
        }
        let Some(name_node) = name_opt else {
            if value.is_none() {
                self.walk_children(node);
            }
            return;
        };
        let name = self.text(name_node).to_owned();
        let declared = ty_opt
            .filter(|ty| self.text(*ty) != "var")
            .map(|ty| self.type_str(ty));
        if let Some(ty) = declared {
            self.declare_local(name, Some(ty), node.span());
        } else {
            let source = value.and_then(|val| self.value_source(val));
            self.declare_local_source(name, source, node.span());
        }
    }

    /// Walks an `instanceof` test, resolving its tested type and declaring any pattern variable.
    pub(crate) fn lower_instanceof(&mut self, node: AstNode<'_>) {
        let parts = instanceof_parts(node);
        if let Some(left) = parts.left
            && !kinds().is_walk_leaf(left.kind_id())
        {
            self.walk(left);
        }
        if let Some(right) = parts.right {
            let ty = self.type_str(right);
            if let Some(name_node) = parts.name {
                let name = self.text(name_node).to_owned();
                self.declare_local(name, Some(ty), node.span());
            } else {
                let elem = ty.trim_end_matches("[]");
                let bare = names::strip_generics_str(elem);
                if !bare.is_empty()
                    && !self.is_type_param(bare)
                    && !matches!(
                        bare,
                        "boolean"
                            | "byte"
                            | "char"
                            | "short"
                            | "int"
                            | "long"
                            | "float"
                            | "double"
                            | "void"
                    )
                {
                    self.use_key(bare);
                    if let Some(call) = self.call.as_ref() {
                        let owned = bare.to_owned();
                        let span = right.span();
                        self.hir.bindings.push(Binding::new(
                            owned.clone(),
                            BindingSource::ExplicitType { type_name: owned },
                            Some(call.idx),
                            span,
                            span,
                        ));
                    }
                }
            }
        }
        if let Some(pattern) = parts.pattern {
            self.declare_pattern(pattern);
        }
    }

    /// Declares the variables bound by a type or record pattern (`Foo f`, `Pt(int x, var y)`).
    pub(crate) fn declare_pattern(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.type_pattern || kind == ks.record_pattern_component {
            let mut ty = None;
            let mut idx = 0_usize;
            for_each_named_child(node, |child| {
                let child_kind = child.kind_id();
                if child_kind == ks.identifier && idx > 0 {
                    let name = self.text(child).to_owned();
                    self.declare_local(name, ty.take(), child.span());
                } else if child_kind == ks.record_pattern {
                    self.declare_pattern(child);
                } else if child_kind == ks.modifiers || ks.is_comment(child_kind) {
                    // Modifiers and comments carry no binding.
                } else if self.text(child) == "var" {
                    // `var` leaves the pattern variable untyped.
                } else {
                    ty = Some(self.type_str(child));
                }
                idx = idx.saturating_add(1);
            });
        } else if kind == ks.record_pattern || kind == ks.record_pattern_body || kind == ks.pattern
        {
            for_each_named_child(node, |child| self.declare_pattern(child));
        } else {
            // Other pattern nodes bind nothing.
        }
    }

    /// Declares the variables of a qualified record pattern (`case Outer.Rec(String s, var t)`),
    /// which the grammar parses as an invocation whose typed arguments are errors.
    fn declare_qualified_record_pattern(&mut self, args: AstNode<'_>) {
        let ks = kinds();
        let args_field = fields().arguments;
        let mut ty = None;
        for_each_named_child(args, |child| {
            let child_kind = child.kind_id();
            if child.is_error() {
                ty = child
                    .named_child(0)
                    .filter(|inner| self.text(*inner) != "var")
                    .map(|inner| self.type_str(inner));
            } else if child_kind == ks.identifier {
                let name = self.text(child).to_owned();
                self.declare_local(name, ty.take(), child.span());
            } else if child_kind == ks.method_invocation {
                ty = None;
                if let Some(inner) = child.child_by_field_id(args_field) {
                    self.declare_qualified_record_pattern(inner);
                }
            } else {
                ty = None;
                self.declare_pattern(child);
            }
        });
    }

    /// Walks a lambda body with its parameters declared as (untyped unless explicit) locals.
    pub(crate) fn lower_lambda(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let start = node.start_byte();
        let mut hint = self.lambda_hints.remove(&start).unwrap_or_default();
        let site = self.lambda_sites.remove(&start);
        self.push_scope(node.span());
        let (params_opt, body_opt) = two_fields(node, fs.parameters, fs.body);
        if let Some(params) = params_opt {
            let params_kind = params.kind_id();
            if params_kind == ks.identifier {
                let name = self.text(params).to_owned();
                let ty = (hint.len() == 1).then(|| hint.pop()).flatten();
                self.declare_lambda_param(name, ty, site.as_ref(), 0, params.span());
            } else if params_kind == ks.formal_parameters {
                let params_span = params.span();
                for param in self.params(params) {
                    if let Some(name) = param.name {
                        self.declare_local(name, Some(param.type_name), params_span);
                    }
                }
            } else {
                let mut ids = Vec::new();
                for_each_named_child(params, |id| {
                    if id.kind_id() == ks.identifier {
                        ids.push(id);
                    }
                });
                if hint.len() != ids.len() {
                    hint.clear();
                }
                let mut types = hint.into_iter();
                for (param_index, id) in (0_u32..).zip(ids) {
                    let name = self.text(id).to_owned();
                    let ty = types.next();
                    self.declare_lambda_param(name, ty, site.as_ref(), param_index, id.span());
                }
            }
        }
        if let Some(body) = body_opt {
            self.walk(body);
        }
        self.pop_scope();
    }
}

impl Lowerer<'_> {
    /// Declares implicitly typed lambda parameter `name` (number `param_index`): with its
    /// hinted type, else typed by the core from where the lambda goes (`site`), else untyped.
    fn declare_lambda_param(
        &mut self,
        name: String,
        hinted: Option<String>,
        site: Option<&LambdaSite>,
        param_index: u32,
        span: Span,
    ) {
        let source = match (hinted, site) {
            (Some(ty), _) => {
                self.declare_local(name, Some(ty), span);
                return;
            }
            (None, Some(LambdaSite::Arg { call, arg_index })) => BindingSource::LambdaParam {
                call: Some(*call),
                arg_index: *arg_index,
                param_index,
                declared: None,
            },
            (None, Some(LambdaSite::Declared(ty))) => BindingSource::LambdaParam {
                call: None,
                arg_index: 0,
                param_index,
                declared: Some(ty.clone()),
            },
            (None, Some(LambdaSite::InferredElement(expr))) if param_index == 0 => {
                BindingSource::FieldAccess { expr: expr.clone() }
            }
            (None, None | Some(LambdaSite::InferredElement(_))) => {
                self.declare_local(name, None, span);
                return;
            }
        };
        self.declare_local_source(name, Some(source), span);
    }

    /// Returns explicit type arguments on a `method_invocation` (`obj.<Foo>get(x)`), or the
    /// type of a unique reference class-literal argument (`get(id, Foo.class)`), so generic
    /// return types (`<T> T get(int, Class<T>)`) can be specialized at the call site.
    fn method_call_type_args(
        &mut self,
        node: AstNode<'_>,
        args: Option<AstNode<'_>>,
    ) -> Vec<String> {
        let ks = kinds();
        let mut out = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.type_arguments {
                for_each_named_child(child, |arg| {
                    let ty = self.type_str(arg);
                    if !ty.is_empty() {
                        out.push(ty);
                    }
                });
            }
        });
        if !out.is_empty() {
            return out;
        }
        let Some(arg_list) = args else {
            return out;
        };
        let mut class_lit_type: Option<String> = None;
        let mut class_lit_count = 0_u32;
        for_each_named_child(arg_list, |arg| {
            if arg.kind_id() == ks.class_literal {
                class_lit_count = class_lit_count.saturating_add(1);
                if class_lit_count == 1
                    && let Some(ty_node) = arg.named_child(0)
                {
                    let tk = ty_node.kind_id();
                    if tk == ks.type_identifier
                        || tk == ks.scoped_type_identifier
                        || tk == ks.generic_type
                    {
                        let ty = self.type_str(ty_node);
                        let bare = names::strip_generics_str(&ty);
                        if bare.contains('/') && !self.is_type_param(bare) {
                            class_lit_type = Some(ty);
                        }
                    }
                }
            }
        });
        if class_lit_count == 1
            && let Some(ty) = class_lit_type
        {
            out.push(ty);
        }
        out
    }
}

/// Collects the identifiers of a dotted name expression (`java.util.Arrays`), returning
/// `false` if it is anything else.
fn dotted_segments<'src>(source: &'src str, node: AstNode<'_>, out: &mut Vec<&'src str>) -> bool {
    let ks = kinds();
    let fs = fields();
    let kind = node.kind_id();
    if kind == ks.identifier {
        out.push(node.text(source));
        true
    } else if kind == ks.field_access || kind == ks.scoped_identifier {
        let (object, field) = if kind == ks.field_access {
            two_fields(node, fs.object, fs.field)
        } else {
            two_fields(node, fs.scope, fs.name)
        };
        match (object, field) {
            (Some(head), Some(last)) if last.kind_id() == ks.identifier => {
                let ok = dotted_segments(source, head, out);
                out.push(last.text(source));
                ok
            }
            _ => false,
        }
    } else {
        false
    }
}

/// The JDK stream type, whose `of(array)` streams the array's elements.
const STREAM: &str = "java/util/stream/Stream";

/// Stream operations that pass each element unchanged to their lambda or the next stage.
const STREAM_PRESERVING: &[&str] = &[
    "distinct",
    "dropWhile",
    "filter",
    "limit",
    "parallel",
    "peek",
    "sequential",
    "skip",
    "sorted",
    "takeWhile",
    "unordered",
];

/// Stream operations whose single lambda argument receives one element.
const STREAM_CONSUMERS: &[&str] = &[
    "allMatch",
    "anyMatch",
    "dropWhile",
    "filter",
    "flatMap",
    "forEach",
    "forEachOrdered",
    "map",
    "mapToDouble",
    "mapToInt",
    "mapToLong",
    "noneMatch",
    "peek",
    "takeWhile",
];

/// `java.util.Set` in key form.
const SET: &str = "java/util/Set";

/// `java.util.Collection` in key form.
const COLLECTION: &str = "java/util/Collection";

/// Library types whose single type argument is their element type.
const ITERABLES: &[&str] = &[
    "java/lang/Iterable",
    "java/util/ArrayDeque",
    "java/util/ArrayList",
    "java/util/Collection",
    "java/util/Deque",
    "java/util/EnumSet",
    "java/util/HashSet",
    "java/util/LinkedHashSet",
    "java/util/LinkedList",
    "java/util/List",
    "java/util/NavigableSet",
    "java/util/PriorityQueue",
    "java/util/Queue",
    "java/util/Set",
    "java/util/SortedSet",
    "java/util/TreeSet",
    "java/util/concurrent/ConcurrentLinkedQueue",
    "java/util/concurrent/CopyOnWriteArrayList",
    "com/google/common/collect/ImmutableCollection",
    "com/google/common/collect/ImmutableList",
    "com/google/common/collect/ImmutableSet",
    "com/google/common/collect/ImmutableSortedSet",
];

/// Library iterator types, whose `next()` returns an element.
const ITERATORS: &[&str] = &["java/util/Iterator", "java/util/ListIterator"];

/// Library key-value entry types, whose `getKey()` / `getValue()` return the key / value.
const ENTRIES: &[&str] = &[
    "java/util/Map$Entry",
    "com/google/common/cache/RemovalNotification",
];

/// Library single-value holder types whose no-arg `get()` returns their held value.
const VALUE_HOLDERS: &[&str] = &[
    "java/lang/ThreadLocal",
    "java/lang/ref/Reference",
    "java/lang/ref/SoftReference",
    "java/lang/ref/WeakReference",
    "java/util/concurrent/CompletableFuture",
    "java/util/concurrent/Future",
    "java/util/concurrent/ScheduledFuture",
    "java/util/concurrent/atomic/AtomicReference",
    "java/util/function/Supplier",
    "com/google/common/base/Supplier",
    "com/google/common/util/concurrent/ListenableFuture",
    "com/google/common/util/concurrent/SettableFuture",
];

/// Library future types whose `get(timeout, unit)` also returns their held value.
const FUTURES: &[&str] = &[
    "java/util/concurrent/CompletableFuture",
    "java/util/concurrent/Future",
    "java/util/concurrent/ScheduledFuture",
    "com/google/common/util/concurrent/ListenableFuture",
    "com/google/common/util/concurrent/SettableFuture",
];

/// Library list types, whose `get(int)` returns an element.
const LISTS: &[&str] = &[
    "java/util/ArrayList",
    "java/util/LinkedList",
    "java/util/List",
    "java/util/concurrent/CopyOnWriteArrayList",
    "com/google/common/collect/ImmutableList",
];

/// Library map types whose two type arguments are their key and value types.
const MAPS: &[&str] = &[
    "java/util/HashMap",
    "java/util/LinkedHashMap",
    "java/util/Map",
    "java/util/NavigableMap",
    "java/util/SortedMap",
    "java/util/TreeMap",
    "java/util/concurrent/ConcurrentHashMap",
    "java/util/concurrent/ConcurrentMap",
    "com/google/common/collect/ImmutableMap",
    "com/google/common/collect/ImmutableSortedMap",
];

/// Returns `true` if `name` is one of the library container accessor methods handled by
/// [`Lowerer::accessed_element_with`].
fn is_accessor_method(name: &str) -> bool {
    matches!(
        name,
        "next"
            | "previous"
            | "getKey"
            | "getValue"
            | "get"
            | "join"
            | "getAndSet"
            | "getFirst"
            | "getLast"
            | "removeFirst"
            | "removeLast"
            | "peek"
            | "poll"
            | "pop"
            | "element"
            | "first"
            | "last"
            | "pollFirst"
            | "pollLast"
            | "peekFirst"
            | "peekLast"
            | "getOrDefault"
            | "compute"
            | "computeIfAbsent"
            | "computeIfPresent"
            | "merge"
            | "firstKey"
            | "lastKey"
            | "orElse"
            | "orElseThrow"
    )
}

/// Returns `true` if `(name, argc)` can match an arm in [`Lowerer::accessed_element_with`].
fn is_accessor_call(name: &str, argc: usize) -> bool {
    matches!(
        (name, argc),
        (
            "next"
                | "previous"
                | "getKey"
                | "getValue"
                | "join"
                | "getFirst"
                | "getLast"
                | "removeFirst"
                | "removeLast"
                | "peek"
                | "poll"
                | "pop"
                | "element"
                | "first"
                | "last"
                | "pollFirst"
                | "pollLast"
                | "peekFirst"
                | "peekLast"
                | "firstKey"
                | "lastKey",
            0,
        ) | ("getAndSet" | "orElse", 1)
            | (
                "getOrDefault" | "compute" | "computeIfAbsent" | "computeIfPresent",
                2
            )
            | ("merge", 3)
            | ("orElseThrow", 0 | 1)
            | ("get", 0..=2)
    )
}

/// The element types a declared library container type yields to its lambdas.
#[derive(Debug)]
enum Elements<'ty> {
    /// A collection or iterable of one element type.
    Single(&'ty str),
    /// A map with key and value types.
    Pair(&'ty str, &'ty str),
    /// A `java.util.Optional` of one value type.
    Optional(&'ty str),
    /// A single-value holder (`Supplier<T>`, `AtomicReference<T>`, `Future<T>`).
    Holder(&'ty str),
}

/// Returns the element types of a declared container type such as
/// `java/util/List<a/B>`; wildcards without a bound and raw types yield nothing.
fn element_types(ty: &str) -> Option<Elements<'_>> {
    let (head, args) = type_args(ty)?;
    match args.as_slice() {
        [elem] if head == "java/util/Optional" => Some(Elements::Optional(elem)),
        [elem] if ITERABLES.contains(&head) => Some(Elements::Single(elem)),
        [key, value] if MAPS.contains(&head) => Some(Elements::Pair(key, value)),
        _ => None,
    }
}

/// Returns the element types of a declared iterator, entry, or single-value holder type.
fn cursor_types(ty: &str) -> Option<Elements<'_>> {
    let (head, args) = type_args(ty)?;
    match args.as_slice() {
        [elem] if ITERATORS.contains(&head) => Some(Elements::Single(elem)),
        [elem] if VALUE_HOLDERS.contains(&head) => Some(Elements::Holder(elem)),
        [key, value] if ENTRIES.contains(&head) => Some(Elements::Pair(key, value)),
        _ => None,
    }
}

/// Returns the lambda parameter types of a declared JDK functional interface type such
/// as `java/util/function/Function<a/B, a/C>` (`[a/B]`).
fn functional_params(ty: &str) -> Option<Vec<String>> {
    let (head, args) = type_args(ty)?;
    let iface = head
        .strip_prefix("java/util/function/")
        .or_else(|| (head == "java/util/Comparator").then_some("Comparator"))?;
    let params = match (iface, args.as_slice()) {
        (
            "Consumer" | "Function" | "Predicate" | "UnaryOperator" | "ToIntFunction"
            | "ToLongFunction" | "ToDoubleFunction",
            [first, ..],
        ) => vec![*first],
        ("BiConsumer" | "BiFunction" | "BiPredicate", [first, second, ..]) => {
            vec![*first, *second]
        }
        ("BinaryOperator" | "Comparator", [elem]) => vec![*elem, *elem],
        _ => return None,
    };
    Some(params.into_iter().map(str::to_owned).collect())
}

/// [`uhdiff_hir::language::Adapter::library_lambda_param`] for Java: the JDK signatures
/// known exactly, from the tables the adapter's own lambda hints use.
pub(crate) fn library_lambda_param(target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
    let index = usize::try_from(param_index).ok()?;
    let found = match target {
        LambdaTarget::Functional { type_text } => {
            // The function type of `Consumer<? super X>` takes an `X` (JLS 9.9).
            let param = functional_params(type_text)?.into_iter().nth(index)?;
            strip_wildcard(&param)?.to_owned()
        }
        LambdaTarget::LibraryCall {
            receiver_type,
            steps,
            method,
            arg_count,
            arg_index,
        } => library_call_params(receiver_type, steps, method, arg_count, arg_index)?
            .into_iter()
            .nth(index)?,
    };
    // Only a class type the core can place: not a type parameter or primitive.
    names::strip_generics_str(&found)
        .contains('/')
        .then_some(found)
}

/// `X` for a type argument `X`, `? extends X` or `? super X`; `None` for a bare `?`.
fn strip_wildcard(raw: &str) -> Option<&str> {
    let text = raw.trim();
    text.strip_prefix('?').map_or(Some(text), |wild| {
        let bound = wild.trim_start();
        bound
            .strip_prefix("extends ")
            .or_else(|| bound.strip_prefix("super "))
            .map(str::trim)
    })
}

/// The element a container's type argument `raw` hands out: `X` for `X` or `? extends X`;
/// `None` for `? super X`, whose elements are only known to be `Object`.
fn element_of(raw: &str) -> Option<String> {
    let text = raw.trim();
    text.strip_prefix('?').map_or_else(
        || Some(text.to_owned()),
        |wild| {
            wild.trim_start()
                .strip_prefix("extends ")
                .map(|bound| bound.trim().to_owned())
        },
    )
}

/// The method name of a chain step `name(..)`, with whether it passes no arguments.
fn step_name(raw: &str) -> Option<(&str, bool)> {
    let step = raw.trim();
    let open = step.find('(')?;
    let name = step.get(..open)?.trim();
    let inner = step.get(open.saturating_add(1)..)?.strip_suffix(')')?;
    (!name.is_empty() && name.chars().all(|ch| ch.is_alphanumeric() || ch == '_'))
        .then_some((name, inner.trim().is_empty()))
}

/// The lambda parameter types of argument `arg_index` of library method `method` (called
/// with `arg_count` arguments) on the value `steps` reach from a `receiver_type`.
fn library_call_params(
    receiver_type: &str,
    steps: &[&str],
    method: &str,
    arg_count: u32,
    arg_index: u32,
) -> Option<Vec<String>> {
    if let Some((STREAM, [elem])) = type_args(receiver_type)
        .as_ref()
        .map(|(head, args)| (*head, args.as_slice()))
    {
        // A declared `Stream<X>`, then element-preserving stages.
        for step in steps {
            let (stage, _) = step_name(step)?;
            if !STREAM_PRESERVING.contains(&stage) {
                return None;
            }
        }
        return (STREAM_CONSUMERS.contains(&method) && arg_count == 1 && arg_index == 0)
            .then(|| element_of(elem).map(|found| vec![found]))
            .flatten();
    }
    let elems = element_types(receiver_type)?;
    let Some((first, rest)) = steps.split_first() else {
        return match (elems, method, arg_count, arg_index) {
            (Elements::Single(elem), "forEach" | "removeIf", 1, 0)
            | (Elements::Optional(elem), "ifPresent" | "map" | "filter" | "flatMap", 1, 0) => {
                Some(vec![element_of(elem)?])
            }
            (Elements::Optional(elem), "ifPresentOrElse", 2, 0) => Some(vec![element_of(elem)?]),
            (Elements::Pair(key, value), "forEach" | "replaceAll", 1, 0)
            | (Elements::Pair(key, value), "compute" | "computeIfPresent", 2, 1) => {
                Some(vec![element_of(key)?, element_of(value)?])
            }
            (Elements::Pair(key, _), "computeIfAbsent", 2, 1) => Some(vec![element_of(key)?]),
            (Elements::Pair(_, value), "merge", 3, 2) => {
                let merged = element_of(value)?;
                Some(vec![merged.clone(), merged])
            }
            _ => None,
        };
    };
    // `collection.stream()` then element-preserving stages, ending at a one-lambda consumer.
    let Elements::Single(elem) = elems else {
        return None;
    };
    let (source, no_args) = step_name(first)?;
    if !(no_args && matches!(source, "stream" | "parallelStream")) {
        return None;
    }
    for step in rest {
        let (stage, _) = step_name(step)?;
        if !STREAM_PRESERVING.contains(&stage) {
            return None;
        }
    }
    (STREAM_CONSUMERS.contains(&method) && arg_count == 1 && arg_index == 0)
        .then(|| element_of(elem).map(|found| vec![found]))
        .flatten()
}

/// Splits a generic type string into its head and top-level type arguments; raw types and
/// unbounded wildcards yield nothing.
fn type_args(ty: &str) -> Option<(&str, Vec<&str>)> {
    let open = ty.find('<')?;
    let inner = ty.get(open.saturating_add(1)..)?.strip_suffix('>')?;
    let head = ty.get(..open)?;
    let mut args = Vec::new();
    let mut depth = 0_i32;
    let mut start = 0_usize;
    for (offset, ch) in inner.char_indices() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0_i32 => {
                args.push(inner.get(start..offset)?.trim());
                start = offset.saturating_add(1);
            }
            _ => {}
        }
    }
    args.push(inner.get(start..)?.trim());
    if args.iter().any(|arg| arg.is_empty() || *arg == "?") {
        return None;
    }
    Some((head, args))
}

/// Returns `true` if `ty` is one of Java's eight primitive types.
fn is_primitive_type(ty: &str) -> bool {
    matches!(
        ty,
        "boolean" | "byte" | "short" | "char" | "int" | "long" | "float" | "double"
    )
}

/// Returns `true` if `ty` is one of Java's seven numeric primitive types.
fn is_numeric_primitive(ty: &str) -> bool {
    matches!(
        ty,
        "byte" | "short" | "char" | "int" | "long" | "float" | "double"
    )
}

/// Returns `true` if `ty` is one of Java's five integral primitive types.
fn is_integral_primitive(ty: &str) -> bool {
    matches!(ty, "byte" | "short" | "char" | "int" | "long")
}

/// Applies Java unary numeric promotion (JLS 5.6.1): `byte`/`short`/`char` widen to `int`.
fn unary_numeric_promote(ty: &str) -> &str {
    match ty {
        "byte" | "short" | "char" => "int",
        _ => ty,
    }
}

/// Applies Java binary numeric promotion (JLS 5.6.2) to two numeric primitive types.
fn binary_numeric_promote(lhs: &str, rhs: &str) -> Option<&'static str> {
    if !is_numeric_primitive(lhs) || !is_numeric_primitive(rhs) {
        return None;
    }
    if lhs == "double" || rhs == "double" {
        Some("double")
    } else if lhs == "float" || rhs == "float" {
        Some("float")
    } else if lhs == "long" || rhs == "long" {
        Some("long")
    } else {
        Some("int")
    }
}
