//! Callable bodies: local scopes, call sites, and receiver-chain lowering.

use alloc::borrow::Cow;
use core::num::NonZeroU16;

use uhdiff_hir::hir::{Binding, BindingSource, CallSite, TypeKind, lambda_result_binding};
use uhdiff_hir::language::LambdaTarget;
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{
    AstNode, TreeCursor, enhanced_for_parts, fields, for_each_named_child,
    for_each_named_child_cursor, instanceof_parts, kinds, three_fields, two_fields,
    var_declarator_parts,
};
use crate::extract::{Frame, LambdaSite, Lowerer, Scope, simple_name};
use crate::fx::{FxHashMap, FxHashSet};
use crate::{jdk, names};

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
        } else if kind == ks.return_statement {
            self.lower_lambda_return(node);
            self.walk_children_cursor(cursor);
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
            call.scopes.push(Scope {
                span,
                locals,
                type_params: FxHashMap::default(),
            });
        }
    }

    /// Closes the innermost local scope.
    pub(crate) fn pop_scope(&mut self) {
        if let Some(call) = self.call.as_mut()
            && let Some(mut scope) = call.scopes.pop()
        {
            let idx = call.idx;
            self.local_types
                .retain(|local| local.call != idx || local.scope != scope.span);
            if scope.locals.capacity() > 0 {
                scope.locals.clear();
                self.scope_pool.push(scope.locals);
            }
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
                let ty = self.infer_arg_type(arg).or_else(|| self.arg_expr(arg));
                types.push(ty);
            }
        });
        types
    }

    /// An argument the extractor cannot type itself but the core can, as `#expr:<chain>`
    /// ([`CallSite::arg_types`]): a call result (`add(Name.get(c))`) or a field chain
    /// (`add(other.spec)`), lowered like a receiver.
    fn arg_expr(&mut self, arg: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let kind = arg.kind_id();
        if kind != ks.method_invocation && kind != ks.field_access {
            return None;
        }
        self.lower_expr(arg).map(|chain| format!("#expr:{chain}"))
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
            self.use_key(names::STRING_EXPLICIT);
            Some(names::STRING_EXPLICIT.to_owned())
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
        } else if kind == ks.lambda_expression {
            Some(names::function_arg_with_arity(lambda_arity(expr)))
        } else if kind == ks.method_reference {
            Some(names::function_arg_with_arity(method_ref_arity(expr)))
        } else if kind == ks.class_literal {
            Some(self.class_literal_type(expr))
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
            self.declared_type_of(expr)
                .map(Cow::into_owned)
                .or_else(|| self.infer_jdk_call_value_type(expr))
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

    /// The type of the class literal `expr`: `java/lang/Class<com/acme/Pet>` for `Pet.class`
    /// (JLS 15.8.2), and the raw `java/lang/Class` for a primitive, an array or a type
    /// parameter's, whose type argument binds nothing a call could use.
    fn class_literal_type(&mut self, expr: AstNode<'_>) -> String {
        let ks = kinds();
        let named = expr.named_child(0).filter(|ty| {
            let kind = ty.kind_id();
            kind == ks.type_identifier
                || kind == ks.scoped_type_identifier
                || kind == ks.generic_type
        });
        let Some(ty_node) = named else {
            return names::CLASS.to_owned();
        };
        let ty = self.type_str(ty_node);
        let bare = names::strip_generics_str(&ty);
        if bare.contains('/') && !self.is_type_param(bare) {
            format!("{}<{bare}>", names::CLASS)
        } else {
            names::CLASS.to_owned()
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
        if self
            .declared
            .get(&owner)
            .is_some_and(|members| members.enum_constants.contains(field_name))
        {
            return Some(owner);
        }
        if let Some(field_ty) = self
            .frames
            .iter()
            .rev()
            .find(|frame| frame.key == owner)
            .and_then(|frame| frame.field_types.get(field_name))
        {
            return Some(field_ty.clone());
        }
        jdk::field(&self.jdk_view(&owner), field_name).map(|(field_ty, _is_static)| field_ty)
    }

    /// Infers the return type of a JDK `method_invocation` expression (`s.length()`,
    /// `l.size()`, `d.toMillis()`, `Math.max(1, 2)`), keeping primitive return types for
    /// overload selection (JAVA5-6).
    fn infer_jdk_call_value_type(&mut self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let (object_opt, name_opt, args_opt) = three_fields(expr, fs.object, fs.name, fs.arguments);
        let method_name = self.text(name_opt?);
        let raw_recv = if let Some(obj) = object_opt {
            self.type_path(obj).or_else(|| self.infer_arg_type(obj))?
        } else {
            let (qual, outer) = self.bare_receiver(method_name);
            if !outer.is_empty() || qual == "this" {
                return None;
            }
            qual
        };
        let recv_ty = self.jdk_view(&raw_recv);
        let arg_owned: Option<Vec<Option<String>>> = args_opt.map(|list| {
            let mut types = Vec::new();
            for_each_named_child(list, |arg| {
                if !ks.is_comment(arg.kind_id()) {
                    types.push(self.infer_arg_type(arg));
                }
            });
            types
        });
        let arg_refs: Option<Vec<Option<&str>>> = arg_owned
            .as_ref()
            .map(|args| args.iter().map(Option::as_deref).collect());
        jdk::call_value_type(&recv_ty, method_name, arg_refs.as_deref())
            .filter(|ret| !ret.contains(['\'', '?']))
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
            && (left_ty
                .as_deref()
                .is_some_and(|ty| matches!(ty, names::STRING | names::STRING_EXPLICIT))
                || right_ty
                    .as_deref()
                    .is_some_and(|ty| matches!(ty, names::STRING | names::STRING_EXPLICIT)))
        {
            self.use_key(names::STRING_EXPLICIT);
            return Some(names::STRING_EXPLICIT.to_owned());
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
        if ty == "<null>" || names::is_function_arg(&ty) {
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

    /// Lowers the ternary `node` as a receiver: `(c ? a : b).m()` has both arms' static type
    /// when they agree (JLS 15.25), and `c ? null : x` the type of `x` (the null type
    /// converts to any reference).
    fn lower_ternary(&mut self, node: AstNode<'_>) -> Option<String> {
        if let Some(ty) = self.infer_arg_type(node).filter(|ty| ty.contains('/')) {
            return Some(self.type_root(&ty));
        }
        let fs = fields();
        let (cons, alt) = two_fields(node, fs.consequence, fs.alternative);
        let null_kind = kinds().null_literal;
        match (cons?, alt?) {
            (arm, null) | (null, arm)
                if null.kind_id() == null_kind && arm.kind_id() != null_kind =>
            {
                self.lower_expr(arm)
            }
            _ => None,
        }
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
            self.lower_field_access_expr(node)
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
                Some(obj) => match self.intersection_receiver_for(obj, name) {
                    Some(root) => root,
                    None => self.lower_expr(obj)?,
                },
                None => self.bare_qualifier(name),
            };
            let call_type_args = self.method_call_type_args(node);
            if call_type_args.is_empty() {
                Some(format!("{base}.{name}()"))
            } else {
                Some(format!("{base}.{name}<{}>()", call_type_args.join(", ")))
            }
        } else if kind == ks.parenthesized_expression {
            self.lower_expr(node.named_child(0)?)
        } else if kind == ks.ternary_expression {
            self.lower_ternary(node)
        } else if kind == ks.binary_expression {
            self.infer_binary_type(node)
                .filter(|ty| ty.contains('/'))
                .map(|ty| self.type_root(&ty))
        } else if kind == ks.object_creation_expression || kind == ks.cast_expression {
            let ty = node.child_by_field_id(fs.type_)?;
            let key = self.type_str(ty);
            Some(self.type_root(&key))
        } else if kind == ks.string_literal || kind == ks.text_block {
            Some(self.type_root(names::STRING_EXPLICIT))
        } else if kind == ks.class_literal {
            Some(self.type_root(names::CLASS))
        } else if kind == ks.array_access {
            let array = self.lower_expr(node.child_by_field_id(fs.array)?)?;
            Some(format!("{array}[0]"))
        } else {
            None
        }
    }

    /// Lowers a `field_access` expression (`Outer.this`, `System.out`, `obj.field`) into a
    /// receiver chain.
    fn lower_field_access_expr(&mut self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let (object_opt, field_opt) = two_fields(node, fs.object, fs.field);
        let object = object_opt?;
        let field = field_opt?;
        let field_kind = field.kind_id();
        if field_kind == ks.this_kw {
            let key = self.type_path(object)?;
            return Some(self.type_root(&key));
        }
        if field_kind != ks.identifier {
            return None;
        }
        if let Some(key) = self.type_path(node) {
            return Some(self.type_root(&key));
        }
        // `System.out` / `System.err` are `PrintStream`s, `System.in` an `InputStream`.
        let stream = match self.text(field) {
            "out" | "err" => Some("java/io/PrintStream"),
            "in" => Some("java/io/InputStream"),
            _ => None,
        };
        if let Some(stream_key) = stream
            && self
                .type_path(object)
                .is_some_and(|key| self.jdk_view(&key) == "java/lang/System")
        {
            return Some(self.type_root(stream_key));
        }
        let base = self.lower_expr(object)?;
        Some(format!("{base}.{}", self.text(field)))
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
            // A nested class between here and the declaring one may inherit a field of the
            // name from a supertype this file does not show; the core looks it up on `this`
            // first ([`CallSite::outer_receivers`] names the enclosing classes after it).
            let hidden = self
                .frames
                .iter()
                .rev()
                .take(depth)
                .any(|frame| self.member_inheritance(frame, name, true) != Inherited::No);
            if depth == 0 || hidden {
                return format!("this.{name}");
            }
            return format!("{}.{name}", self.type_root(&owner));
        }
        if let Some(owners) = self.static_members.get(name).cloned() {
            if let [only] = owners.as_slice() {
                return format!("{}.{name}", self.type_root(only));
            }
            return format!("this.{name}");
        }
        // A capitalized name no enclosing class declares or can inherit as a field, and no
        // static import brings in, names a type, even one not spelled like one (`B.mk()`).
        let surely_type = || {
            name.starts_with(|ch: char| ch.is_ascii_uppercase())
                && self.static_globs.is_empty()
                && self
                    .frames
                    .iter()
                    .all(|frame| self.member_inheritance(frame, name, true) == Inherited::No)
        };
        if self.is_type_like(name) || surely_type() {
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
                || !self.is_jdk_key(&nested.super_key)
                || self.inherits_field(&nested.key, name)
            {
                break;
            }
            if !self.is_jdk_key(&enclosing.super_key) || self.inherits_field(&enclosing.key, name) {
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
                let jdk_base = self.jdk_view(&base);
                let is_jdk_non_nested = names::jdk_type_has_field(&jdk_base, field_name)
                    == Some(true)
                    || (jdk::is_known(&jdk_base)
                        && !jdk::is_known(&format!("{jdk_base}${field_name}")));
                if is_field || is_jdk_non_nested {
                    return None;
                }
                let key = format!("{base}${field_name}");
                self.use_key(&key);
                return Some(key);
            }
            let pkg = self.package_path(object)?;
            let key = if pkg == "java"
                || pkg == "javax"
                || pkg.starts_with("java/")
                || pkg.starts_with("javax/")
            {
                format!("{pkg}#fqn/{field_name}")
            } else {
                format!("{pkg}/{field_name}")
            };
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
    pub(crate) fn bare_qualifier(&mut self, name: &str) -> String {
        self.bare_receiver(name).0
    }

    /// Returns the receiver of an unqualified call `name(...)` and, when it is left on `this`
    /// for the core to decide, the types to search after `this`'s own hierarchy
    /// ([`CallSite::outer_receivers`]), innermost first.
    ///
    /// JLS 15.12.1 searches the innermost class with all its supertypes, then each
    /// enclosing class outward the same way, then a single static import, then the static
    /// imports on demand. Where this file shows every supertype on the way, the receiver is
    /// decided here; where a supertype declared elsewhere may hold the name, the call stays
    /// on `this` and lists the enclosing classes and imports for the core, which sees every
    /// workspace supertype.
    pub(crate) fn bare_receiver(&mut self, name: &str) -> (String, Vec<String>) {
        let owner = self
            .frames
            .iter()
            .rev()
            .position(|frame| frame.members.methods.contains(name));
        let searched = owner.unwrap_or(self.frames.len());
        let mut unknown = false;
        for frame in self.frames.iter().rev().take(searched) {
            match self.member_inheritance(frame, name, false) {
                Inherited::Yes => return ("this".to_owned(), Vec::new()),
                Inherited::Unknown => unknown = true,
                Inherited::No => {}
            }
        }
        if let Some(depth) = owner {
            if depth == 0 {
                return ("this".to_owned(), Vec::new());
            }
            if !unknown {
                let key = self
                    .frames
                    .iter()
                    .rev()
                    .nth(depth)
                    .map_or_else(String::new, |frame| frame.key.clone());
                return (self.type_root(&key), Vec::new());
            }
            let enclosing = self.enclosing_keys(depth);
            return ("this".to_owned(), enclosing);
        }
        // A single static import shadows the imports on demand (JLS 6.4.1).
        let imports = self
            .static_members
            .get(name)
            .cloned()
            .unwrap_or_else(|| self.static_globs.clone());
        if !unknown && let [only] = imports.as_slice() {
            let key = only.clone();
            return (self.type_root(&key), Vec::new());
        }
        if imports.is_empty() {
            return ("this".to_owned(), Vec::new());
        }
        let mut receivers = if unknown {
            self.enclosing_keys(self.frames.len().saturating_sub(1))
        } else {
            Vec::new()
        };
        for key in &imports {
            self.use_key(key);
        }
        receivers.extend(imports);
        ("this".to_owned(), receivers)
    }

    /// The keys of the classes enclosing the innermost one, innermost first, up to `depth`
    /// frames out.
    fn enclosing_keys(&self, depth: usize) -> Vec<String> {
        self.frames
            .iter()
            .rev()
            .skip(1)
            .take(depth)
            .map(|frame| names::strip_generics(&frame.key))
            .collect()
    }

    /// Whether `frame`'s class inherits a member named `name` (a method, or a field when
    /// `field`): [`Inherited::Yes`] from `java.lang.Object` or a supertype whose declaration
    /// this file holds, or a JDK supertype that has it ([`names::jdk_type_declares`]: the
    /// JDK's API is fixed); [`Inherited::No`] when every supertype, transitively, is one of
    /// those and none declares it; otherwise
    /// [`Inherited::Unknown`]. A JDK supertype's fields are read from the same table
    /// ([`names::jdk_type_has_field`]: `out` of a `FilterWriter`, `lock` of a `Reader`).
    pub(crate) fn member_inheritance(&self, frame: &Frame, name: &str, field: bool) -> Inherited {
        if !field && names::OBJECT_METHODS.contains(&name) {
            return Inherited::Yes;
        }
        let mut pending: Vec<&str> = self
            .supers
            .get(&frame.key)
            .into_iter()
            .flatten()
            .map(String::as_str)
            .collect();
        if matches!(frame.super_key.as_str(), names::ENUM | names::RECORD) {
            pending.push(frame.super_key.as_str());
        }
        let mut seen: FxHashSet<&str> = FxHashSet::default();
        let mut unknown = false;
        while let Some(base) = pending.pop() {
            if base == names::OBJECT || !seen.insert(base) {
                continue;
            }
            if let Some(members) = self.declared.get(base) {
                let declares = if field {
                    members.fields.contains(name)
                } else {
                    members.methods.contains(name)
                };
                if declares {
                    return Inherited::Yes;
                }
                match self.supers.get(base) {
                    Some(next) => pending.extend(next.iter().map(String::as_str)),
                    // Declared later in this file: its supertypes are not read yet.
                    None => unknown = true,
                }
                continue;
            }
            let jdk = self.jdk_view(base);
            let declares = if field {
                names::jdk_type_has_field(&jdk, name)
            } else {
                names::jdk_type_declares(&jdk, name)
            };
            match declares {
                Some(true) => return Inherited::Yes,
                Some(false) => {}
                None => unknown = true,
            }
        }
        if unknown {
            Inherited::Unknown
        } else {
            Inherited::No
        }
    }

    /// The chain root of `X.super.m()` (JLS 15.12.1): with `X` an enclosing class, its
    /// superclass, whose `m` runs; otherwise `X` names an interface, whose own `m` runs
    /// (`X` is a type name, never a field of `this`).
    fn qualified_super_root(&mut self, obj: AstNode<'_>) -> Option<String> {
        let written = self.text(obj);
        let enclosing_super = self
            .frames
            .iter()
            .rev()
            .find(|frame| {
                frame.key.rsplit(['/', '$']).next() == Some(written)
                    && frame.super_key != names::OBJECT
            })
            .map(|frame| frame.super_key.clone());
        let key = match enclosing_super {
            Some(key) => key,
            None if !written.contains('.') => self.resolve_simple(written),
            None => return None,
        };
        Some(self.type_root(&key))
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
        let (interface_super, non_virtual) = super_call_kind(node, object);
        let (mut qualifier, mut outer) = match object {
            Some(obj) => (
                self.intersection_receiver_for(obj, name)
                    .or_else(|| self.lower_expr(obj))
                    .unwrap_or_else(|| self.raw(obj)),
                Vec::new(),
            ),
            None => self.bare_receiver(name),
        };
        if interface_super
            && let Some(obj) = object
            && let Some(root) = self.qualified_super_root(obj)
        {
            qualifier = root;
        }
        // A bare call left on `this` may run a method an enclosing instance's class inherits.
        if object.is_none() && qualifier == "this" && outer.is_empty() {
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
        // A chain on a member of the implicit `this` (`repo.save()`, `getRepo().save()`) that
        // `this`'s own hierarchy turns out not to have is an enclosing instance's, or (for a
        // method) a statically imported one's: the same search as for a bare call.
        if object.is_some()
            && let Some(rest) = qualifier.strip_prefix("this.")
        {
            let root = rest.split(['.', '(', '<']).next().unwrap_or(rest);
            let is_call = rest
                .get(root.len()..)
                .is_some_and(|after| after.starts_with(['(', '<']));
            let receivers = if is_call {
                let method = root.to_owned();
                self.bare_receiver(&method).1
            } else {
                self.enclosing_keys(self.frames.len())
            };
            for key in receivers {
                let typed = self.type_root(&key);
                outer.push(typed);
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
            } else if kind == ks.method_reference {
                let result = self
                    .unbound_ref_result(call, arg_index, arg)
                    .or_else(|| self.method_ref_result(arg));
                if let Some(source) = result {
                    let name = lambda_result_binding(call, arg_index);
                    self.bind_lambda_result(name, source, arg.span());
                }
            } else {
                // Any other argument has a type of its own.
            }
            arg_index = arg_index.saturating_add(1);
        });
        has_lambda
    }

    /// What the method reference `node` (argument `arg_index` of the call at `call`) returns
    /// when it names an instance method of a generic JDK type by the type alone
    /// (`Map.Entry::getValue`, `List::stream`): the reference is `x -> x.getValue()` for the
    /// value the functional interface it is passed for hands it (JLS 15.13.1), so the result
    /// is that method's on a hidden parameter the core types like a lambda's
    /// ([`UNBOUND_RECEIVER`]), type arguments included. `None` for any other reference.
    fn unbound_ref_result(
        &mut self,
        call: Span,
        arg_index: u32,
        node: AstNode<'_>,
    ) -> Option<BindingSource> {
        let ks = kinds();
        if node.named_child_count() != 2 {
            return None;
        }
        let first = node.named_child(0)?;
        let method = node.named_child(1)?;
        if method.kind_id() != ks.identifier {
            return None;
        }
        let first_kind = first.kind_id();
        let key = if first_kind == ks.type_identifier || first_kind == ks.scoped_type_identifier {
            self.type_str(first)
        } else {
            self.type_path(first)?
        };
        let name = self.text(method);
        if !jdk::unbound_ref_reads_receiver(&self.jdk_view(&key), name) {
            return None;
        }
        let idx = self.call.as_ref()?.idx;
        let span = node.span();
        self.hir.bindings.push(Binding::new(
            UNBOUND_RECEIVER.to_owned(),
            BindingSource::LambdaParam {
                call: Some(call),
                arg_index,
                param_index: 0,
                declared: None,
            },
            Some(idx),
            span,
            span,
        ));
        Some(BindingSource::FieldAccess {
            expr: format!("{UNBOUND_RECEIVER}.{name}()"),
        })
    }

    /// What invoking the method reference `node` returns, as a binding source: the type a
    /// constructor reference creates (`Pet::new`, `Pet[]::new`), else the referenced method's
    /// result as a chain the core types (`com/acme/Pet.getOwner()` for `Pet::getOwner`,
    /// `this.convert()` for `this::convert`).
    fn method_ref_result(&mut self, node: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let count = node.named_child_count();
        let first = node.named_child(0)?;
        let first_kind = first.kind_id();
        let is_type = first_kind == ks.type_identifier
            || first_kind == ks.scoped_type_identifier
            || first_kind == ks.generic_type;
        if count == 1 {
            // `Type::new`: the grammar keeps only the type as a named child.
            let type_name = if is_type || first_kind == ks.array_type {
                self.type_str(first)
            } else {
                self.type_path(first)?
            };
            return Some(BindingSource::ExplicitType { type_name });
        }
        let method = node.named_child(count.saturating_sub(1))?;
        if method.kind_id() != ks.identifier {
            return None;
        }
        let qualifier = if is_type {
            let key = self.type_str(first);
            self.type_root(&key)
        } else {
            self.lower_expr(first)?
        };
        Some(BindingSource::FieldAccess {
            expr: format!("{qualifier}.{}()", self.text(method)),
        })
    }

    /// Binds what a lambda or method reference returns under `name`
    /// ([`lambda_result_binding`]), typed where `span` is.
    fn bind_lambda_result(&mut self, name: String, source: BindingSource, span: Span) {
        if let Some(call) = self.call.as_ref() {
            self.hir
                .bindings
                .push(Binding::new(name, source, Some(call.idx), span, span));
        }
    }

    /// Binds the value of `expr`, which the lambda whose results are bound under `name`
    /// returns: its type where the extractor knows it, else its chain for the core, else the
    /// unknown type `?`. A `null` says nothing of the type.
    fn bind_lambda_value(&mut self, name: &str, expr: AstNode<'_>) {
        let source = match self.infer_arg_type(expr) {
            Some(ty) if ty == "<null>" => return,
            Some(ty) if !names::is_function_arg(&ty) => {
                BindingSource::ExplicitType { type_name: ty }
            }
            Some(_) | None => self.lower_expr(expr).map_or_else(
                || BindingSource::ExplicitType {
                    type_name: "?".to_owned(),
                },
                |chain| BindingSource::FieldAccess { expr: chain },
            ),
        };
        self.bind_lambda_result(name.to_owned(), source, expr.span());
    }

    /// Handles a `return` statement: binds the return value for an enclosing call-argument
    /// lambda, or hints lambda parameter types from the enclosing method's return type when
    /// returning a lambda directly (JAVA5-9).
    fn lower_lambda_return(&mut self, node: AstNode<'_>) {
        let Some((in_lambda, lambda_name, return_type)) = self.call.as_ref().map(|call| {
            (
                !call.lambda_results.is_empty(),
                call.lambda_results.last().cloned().flatten(),
                call.return_type.clone(),
            )
        }) else {
            return;
        };
        let ks = kinds();
        let mut value = None;
        for_each_named_child(node, |child| {
            if value.is_none() && !ks.is_comment(child.kind_id()) {
                value = Some(child);
            }
        });
        let Some(expr) = value else {
            return;
        };
        if let Some(name) = lambda_name {
            self.bind_lambda_value(&name, expr);
        } else if !in_lambda && let Some(ret_ty) = return_type {
            self.hint_lambda_target(&ret_ty, expr);
        } else {
            // Inside a non-argument lambda block, or a void/constructor return.
        }
    }

    /// If `obj` is a local, parameter, or field whose declared type is an intersection-bounded
    /// type parameter (`<M extends AccessibleObject & Member>`), returns the `type_root` of the
    /// first bound declaring or inheriting `method` (falling back to the first bound).
    fn intersection_receiver_for(&mut self, obj: AstNode<'_>, method: &str) -> Option<String> {
        let tp = self.receiver_type_param(obj)?;
        let bounds = self.intersection_bounds(&tp)?.to_vec();
        let chosen = bounds
            .iter()
            .find(|bound| {
                let bare = names::strip_generics_str(bound);
                self.same_file_declares_method(bare, method)
                    || names::jdk_type_declares(&self.jdk_view(bare), method) == Some(true)
            })
            .or_else(|| bounds.first())?;
        Some(self.type_root(chosen))
    }

    /// Returns the declared type-parameter name of `obj` if `obj` is a local, parameter, or
    /// field typed by an intersection-bounded type parameter.
    fn receiver_type_param(&self, mut obj: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        while obj.kind_id() == ks.parenthesized_expression {
            obj = obj.named_child(0)?;
        }
        let kind = obj.kind_id();
        if kind == ks.identifier {
            let name = self.text(obj);
            if let Some(call) = self.call.as_ref() {
                for scope in call.scopes.iter().rev() {
                    if let Some(tp) = scope.type_params.get(name) {
                        return Some(tp.clone());
                    }
                    if scope.locals.contains_key(name) {
                        return None;
                    }
                }
            }
            if let Some(innermost) = self.frames.last() {
                if let Some(ty) = innermost.field_types.get(name) {
                    return Some(ty.clone());
                }
                if innermost.members.fields.contains(name) || innermost.super_key != names::OBJECT {
                    return None;
                }
            }
            for frame in self.frames.iter().rev().skip(1) {
                if let Some(ty) = frame.field_types.get(name) {
                    return Some(ty.clone());
                }
                if frame.members.fields.contains(name) || frame.super_key != names::OBJECT {
                    return None;
                }
            }
        } else if kind == ks.field_access {
            let (object_opt, field_opt) = two_fields(obj, fs.object, fs.field);
            let recv = object_opt?;
            let field_name = self.text(field_opt?);
            if recv.kind_id() == ks.this_kw {
                return self.frames.last()?.field_types.get(field_name).cloned();
            }
            if recv.kind_id() == ks.identifier {
                let recv_name = self.text(recv);
                return self
                    .frames
                    .iter()
                    .rev()
                    .find(|frame| simple_name(&frame.key) == recv_name)
                    .and_then(|frame| frame.field_types.get(field_name))
                    .cloned();
            }
        } else {
            // Other expressions do not denote a declared variable or field.
        }
        None
    }

    /// Returns `true` if `key` or any supertype declared in this file declares `method`.
    fn same_file_declares_method(&self, key: &str, method: &str) -> bool {
        let mut pending = vec![key];
        let mut seen = FxHashSet::default();
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            if let Some(members) = self.declared.get(current)
                && members.methods.contains(method)
            {
                return true;
            }
            if let Some(bases) = self.supers.get(current) {
                for base in bases {
                    pending.push(names::strip_generics_str(base));
                }
            }
        }
        false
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
                    || self.jdk_glob_key(name).is_some_and(|found| found == key),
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
        let head_norm = names::strip_fqn_marker(names::strip_generics_str(&ty));
        let head = head_norm.as_ref();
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
        if bound.starts_with('?') || bare.ends_with("[]") {
            return None;
        }
        if self.is_type_param(bare) {
            // An element of a bounded type parameter `T extends Shape` is a `Shape`.
            return (bare == bound)
                .then(|| self.erase_type_param_ref(bare))
                .flatten()
                .map(str::to_owned);
        }
        Some(bound.to_owned())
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
        if !self.is_jdk_key(&key) {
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
            let first_site = self.hir.calls.len();
            self.emit_call(&callee, root, node.span(), None);
            self.mark_function_references(first_site);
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
        let first_site = self.hir.calls.len();
        self.emit_call(name, qualifier, node.span(), None);
        self.mark_function_references(first_site);
    }

    /// Marks the call sites emitted from `first` on as function references: a method
    /// reference (`this::work`, `Foo::new`) names the method as a value at its line and does
    /// not call it there (a `function_ref` edge).
    fn mark_function_references(&mut self, first: usize) {
        for site in self.hir.calls.get_mut(first..).into_iter().flatten() {
            site.function_reference = true;
        }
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
        // `var list = new ArrayList<Handler>()` holds an `ArrayList<Handler>`: keep the
        // written type arguments, which give `list.get(0)` and `for (var h : list)` their
        // element type (an anonymous class body or a diamond `<>` has none to keep).
        if kind == ks.object_creation_expression
            && value.child_by_field_id(fields().body).is_none()
            && let Some(ty) = value.child_by_field_id(fields().type_)
            && ty.kind_id() == ks.generic_type
        {
            let type_name = self.type_str(ty);
            if type_name.contains('<') {
                return Some(BindingSource::ExplicitType { type_name });
            }
        }
        // `var o = Optional.of(new Handler())`, `var l = List.of(h1, h2)`: a JDK factory
        // whose element type is its first argument's.
        if kind == ks.method_invocation
            && let Some(type_name) = self.factory_value_type(value)
        {
            return Some(BindingSource::ExplicitType { type_name });
        }
        self.lower_expr(value)
            .map(|expr| BindingSource::FieldAccess { expr })
    }

    /// The type `Optional<T>` / `List<T>` / `Set<T>` of a JDK factory call
    /// (`Optional.of(x)`, `Optional.ofNullable(x)`, `List.of(x, ..)`, `Set.of(x, ..)`,
    /// `Arrays.asList(x, ..)`) whose first argument the extractor types as a class.
    fn factory_value_type(&mut self, call: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let (object, name, args) = three_fields(call, fs.object, fs.name, fs.arguments);
        let written = self.type_path(object?)?;
        let owner = self.jdk_view(&written);
        let container = match (owner.as_str(), self.text(name?)) {
            ("java/util/Optional", "of" | "ofNullable") => "java/util/Optional",
            ("java/util/List", "of") | ("java/util/Arrays", "asList") => "java/util/List",
            ("java/util/Set", "of") => "java/util/Set",
            _ => return None,
        };
        let first = args?.named_child(0)?;
        let elem = self.infer_arg_type(first)?;
        let simple = elem.rsplit('/').next().unwrap_or(&elem);
        let is_class = elem.contains('/')
            && simple.starts_with(|ch: char| ch.is_ascii_uppercase())
            && !elem.ends_with("[]");
        is_class.then(|| format!("{container}<{elem}>"))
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
                let all_jdk = alternatives.iter().all(|ty| self.is_jdk_key(ty));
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
                // `try (existing)`: an effectively final variable or field as the resource.
                if let Some(resource) = node.named_child(0)
                    && let Some(qualifier) = self.lower_expr(resource)
                {
                    self.emit_implicit_close(qualifier, node.span());
                }
            }
            return;
        };
        let name = self.text(name_node).to_owned();
        let declared = ty_opt
            .filter(|ty| self.text(*ty) != "var")
            .map(|ty| self.type_str(ty));
        if let Some(ty) = declared {
            self.declare_local(name.clone(), Some(ty), node.span());
        } else {
            let source = value.and_then(|val| self.value_source(val));
            self.declare_local_source(name.clone(), source, node.span());
        }
        self.emit_implicit_close(name, node.span());
    }

    /// Emits the `close()` call a `try`-with-resources statement makes on each resource when
    /// it ends (JLS 14.20.3), attributed to the resource's declaration.
    fn emit_implicit_close(&mut self, qualifier: String, span: Span) {
        if let Some(call) = self.call.as_ref() {
            self.hir.calls.push(
                CallSite::new(
                    "close".to_owned(),
                    Some(qualifier),
                    Vec::new(),
                    Some(call.idx),
                    span,
                )
                .with_arg_count(0),
            );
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
        // What the lambda returns types the method type parameters of the call it goes to.
        let result_name = match site.as_ref() {
            Some(LambdaSite::Arg { call, arg_index }) => {
                Some(lambda_result_binding(*call, *arg_index))
            }
            Some(LambdaSite::Declared(_) | LambdaSite::InferredElement(_)) | None => None,
        };
        if let Some(body) = body_opt {
            if body.kind_id() == ks.block {
                if let Some(call) = self.call.as_mut() {
                    call.lambda_results.push(result_name);
                }
                self.walk(body);
                if let Some(call) = self.call.as_mut() {
                    let _popped = call.lambda_results.pop();
                }
            } else {
                if let Some(name) = result_name {
                    self.bind_lambda_value(&name, body);
                }
                self.walk(body);
            }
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

    /// Returns the explicit type arguments on a `method_invocation` (`obj.<Foo>get(x)`).
    /// A class-literal argument (`get(id, Foo.class)`) implies none here: it binds a type
    /// parameter only where the method's parameter is a `Class<T>`, which the resolver
    /// infers from the argument's type (`java/lang/Class<Foo>`) and the declared signature.
    fn method_call_type_args(&mut self, node: AstNode<'_>) -> Vec<String> {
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

/// The name of the hidden parameter an unbound receiver method reference stands for
/// (`Map.Entry::getValue` is `x -> x.getValue()`), bound only within the reference: no source
/// identifier can spell it.
const UNBOUND_RECEIVER: &str = "#receiver";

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

/// Whether the extractor's own typing reads the JDK type `key` (its element, entry, holder,
/// stream and functional-interface tables), so a simple name resolving to it keeps the JDK
/// key instead of deferring to a same-package type of that name.
pub(crate) fn is_tabled_jdk_type(key: &str) -> bool {
    [
        ITERABLES,
        MAPS,
        ITERATORS,
        ENTRIES,
        VALUE_HOLDERS,
        FUTURES,
        LISTS,
    ]
    .iter()
    .any(|table| table.contains(&key))
        || matches!(
            key,
            "java/util/Optional" | "java/util/Arrays" | "java/util/Comparator"
        )
        || key.starts_with("java/util/function/")
        || key.starts_with("java/util/stream/")
}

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
    let (head_cow, args) = type_args(ty)?;
    let head = head_cow.as_ref();
    match args.as_slice() {
        [elem] if head == "java/util/Optional" => Some(Elements::Optional(elem)),
        [elem] if ITERABLES.contains(&head) => Some(Elements::Single(elem)),
        [key, value] if MAPS.contains(&head) => Some(Elements::Pair(key, value)),
        _ => None,
    }
}

/// Returns the element types of a declared iterator, entry, or single-value holder type.
fn cursor_types(ty: &str) -> Option<Elements<'_>> {
    let (head_cow, args) = type_args(ty)?;
    let head = head_cow.as_ref();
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
    let (head_cow, args) = type_args(ty)?;
    let head = head_cow.as_ref();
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
            // The function type of `Consumer<? super X>` takes an `X` (JLS 9.9): read from
            // the JDK's API table, which has every JDK functional interface.
            if let Some(param) = jdk::function_param(type_text, index) {
                return Some(param);
            }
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
    if let Some((head, args)) = type_args(receiver_type)
        && head.as_ref() == STREAM
        && let [elem] = args.as_slice()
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
fn type_args(ty: &str) -> Option<(Cow<'_, str>, Vec<&str>)> {
    let open = ty.find('<')?;
    let inner = ty.get(open.saturating_add(1)..)?.strip_suffix('>')?;
    let head = names::strip_fqn_marker(ty.get(..open)?);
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

/// Whether a class inherits a member of some name ([`Lowerer::member_inheritance`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Inherited {
    /// A supertype this file shows declares it.
    Yes,
    /// No supertype declares it: each one, transitively, is shown here and lacks it.
    No,
    /// A supertype declared elsewhere may declare it.
    Unknown,
}

/// Whether the invocation `node` on `object` is `X.super.m()` (`super` beside the `X`
/// object, as the grammar puts it), and whether it names the inherited method statically
/// (JLS 15.12.4.4): `super.m()`, `X.super.m()`, or a `super` field access.
fn super_call_kind(node: AstNode<'_>, object: Option<AstNode<'_>>) -> (bool, bool) {
    let ks = kinds();
    let fs = fields();
    let mut qualified_super = false;
    if object.is_some_and(|obj| obj.kind_id() != ks.super_kw) {
        for_each_named_child(node, |child| {
            qualified_super |= child.kind_id() == ks.super_kw;
        });
    }
    let non_virtual = qualified_super
        || object.is_some_and(|obj| {
            let kind = obj.kind_id();
            kind == ks.super_kw
                || (kind == ks.field_access
                    && obj
                        .child_by_field_id(fs.field)
                        .is_some_and(|field| field.kind_id() == ks.super_kw))
        });
    (qualified_super, non_virtual)
}

/// Parameter count of a lambda expression (`() -> {}` -> `Some(0)`, `x -> x` -> `Some(1)`,
/// `(a, b) -> a` -> `Some(2)`, `(int a, String... b) -> a` -> `Some(2)`).
fn lambda_arity(node: AstNode<'_>) -> Option<usize> {
    let ks = kinds();
    let params = node.child_by_field_id(fields().parameters)?;
    let params_kind = params.kind_id();
    if params_kind == ks.identifier {
        return Some(1);
    }
    let mut count = 0_usize;
    if params_kind == ks.formal_parameters {
        for_each_named_child(params, |child| {
            let kind = child.kind_id();
            if kind == ks.formal_parameter || kind == ks.spread_parameter || child.is_error() {
                count = count.saturating_add(1);
            }
        });
    } else {
        for_each_named_child(params, |child| {
            if child.kind_id() == ks.identifier {
                count = count.saturating_add(1);
            }
        });
    }
    Some(count)
}

/// Arity of a method reference when syntactically fixed (`Type[]::new` always takes 1 `int`
/// size parameter); `None` when overload or bound-vs-unbound disambiguation is deferred.
fn method_ref_arity(node: AstNode<'_>) -> Option<usize> {
    let ks = kinds();
    (node.named_child_count() == 1
        && node
            .named_child(0)
            .is_some_and(|first| first.kind_id() == ks.array_type))
    .then_some(1)
}
