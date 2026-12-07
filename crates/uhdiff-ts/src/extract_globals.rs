//! Values a script hands to other scripts outside `import`/`export`: the properties it defines
//! on the runtime's global object (`window.Store = ..`) and the result of a UMD wrapper's
//! factory, which is both the `CommonJS` module's exports and such a global.
//!
//! A global is recorded as the module-level binding `globalThis.<name>`
//! ([`hir::GLOBAL_OBJECT_BINDING_PREFIX`]): the resolver types `window.<name>`,
//! `globalThis.<name>` and an undeclared bare `<name>` in any file of the workspace by it.

use core::mem;

use uhdiff_hir::hir::{self, Binding, BindingSource, Visibility};
use uhdiff_hir::parse::treesitter::Span;

use super::{Lowerer, unwrap_expr, unwrap_fn};
use crate::ast::{AstNode, for_each_named_child, two_fields};

/// Names a script reaches the runtime's global object by (browser, worker, Node.js, any).
const GLOBAL_OBJECT_NAMES: &[&str] = &["window", "self", "global", "globalThis"];

/// What a UMD wrapper (`(function (root, factory) { .. })(this, function () { .. })`) does
/// with its factory's result.
pub(super) struct Umd<'tree> {
    /// The object literal the factory returns: the module's exports.
    returned: AstNode<'tree>,
    /// The global-object properties the wrapper assigns the result to
    /// (`root.Model = factory()`).
    globals: Vec<String>,
}

/// One entry of an object literal that becomes a module's exports.
enum ExportEntry<'tree> {
    /// `name` or `key: name`: the module-level value `name` exported as `key`.
    Named {
        /// The exported key.
        key: String,
        /// The module-level name the key's value is.
        value: String,
    },
    /// `key() {}` or `key: () => ..`: a function written in the literal.
    Inline {
        /// The exported key.
        key: String,
        /// The function (or method definition) node.
        func: AstNode<'tree>,
    },
}

impl Lowerer<'_> {
    /// The UMD shape of a module-level IIFE whose function is `callee`, called with `args`:
    /// one argument is a function (the factory) whose body ends by returning an object
    /// literal, and the wrapper assigns the factory's result (`factory()`) to `module.exports`
    /// or to a property of the global object (a parameter given `this`, `self`, `window`,
    /// `globalThis` or `global`, or one of those names). `None` for any other IIFE.
    pub(super) fn umd_parts<'tree>(
        &self,
        callee: AstNode<'tree>,
        args: Option<AstNode<'tree>>,
    ) -> Option<Umd<'tree>> {
        let ks = self.ks;
        let mut arg_nodes = Vec::new();
        for_each_named_child(args?, |arg| arg_nodes.push(arg));
        let names: Vec<Option<String>> = self
            .params(callee)
            .list
            .into_iter()
            .map(|param| param.name)
            .collect();
        let (factory_param, factory) = names.iter().zip(&arg_nodes).find_map(|(name, arg)| {
            let func = unwrap_fn(*arg, ks);
            ks.is_function_value(func.kind_id())
                .then_some((name.as_deref()?, func))
        })?;
        let global_params: Vec<&str> = names
            .iter()
            .zip(&arg_nodes)
            .filter(|(_, arg)| self.is_global_object_expr(**arg))
            .filter_map(|(name, _)| name.as_deref())
            .collect();
        let returned = self.returned_object(factory)?;
        let body = callee.child_by_field_id(self.fs.body)?;
        let mut globals = Vec::new();
        let mut exports_module = false;
        self.scan_factory_uses(
            body,
            (factory_param, &global_params),
            &mut globals,
            &mut exports_module,
        );
        globals.sort_unstable();
        globals.dedup();
        (exports_module || !globals.is_empty()).then_some(Umd { returned, globals })
    }

    /// Lowers the inline functions of the factory's returned object as public module-level
    /// callables under their keys, before the factory's body is walked (so the walk leaves
    /// their bodies to them).
    pub(super) fn lower_umd_inline_exports(&mut self, umd: &Umd<'_>) {
        for entry in self.export_entries(umd.returned) {
            if let ExportEntry::Inline { key, func } = entry
                && !self.top_level_names.contains(&key)
            {
                self.module_callable(key, func, Visibility::Public);
            }
        }
    }

    /// Exports the factory's result once the wrapper is lowered: its named entries become the
    /// module's exports ([`Self::publish_export_entries`]) and each global the wrapper assigns
    /// it to is this module's exports.
    pub(super) fn finish_umd(&mut self, umd: &Umd<'_>, span: Span) {
        self.publish_export_entries(umd.returned, span);
        for name in &umd.globals {
            self.global_object_binding(name, hir::GLOBAL_OBJECT_MODULE, span);
        }
    }

    /// Records the named entries of an object literal that is the module's exports
    /// (`module.exports = { parse, run: runAll }`, a UMD factory's result) for
    /// [`Self::finish_published_exports`]: the module-level function an entry names is
    /// exported under its key.
    pub(super) fn publish_export_entries(&mut self, object: AstNode<'_>, span: Span) {
        for entry in self.export_entries(object) {
            if let ExportEntry::Named { key, value } = entry {
                self.published_exports.push((key, value, span));
            }
        }
    }

    /// Applies the exports [`Self::publish_export_entries`] recorded, once every module-level
    /// callable is lowered: a key naming its own value makes that function public; another
    /// key is an alias of the value (as `export { value as key }`).
    pub(super) fn finish_published_exports(&mut self) {
        let extra_public = mem::take(&mut self.published_fn_visibility);
        if !extra_public.is_empty() {
            for callable in &mut self.hir.callables {
                if callable.owner_type.is_none()
                    && callable.visibility == Visibility::File
                    && extra_public.contains(&callable.name)
                {
                    callable.visibility = Visibility::Public;
                }
            }
        }
        for (key, value, span) in mem::take(&mut self.published_exports) {
            // The function reached through the export is as visible as the export.
            for callable in &mut self.hir.callables {
                if callable.owner_type.is_none()
                    && callable.name == value
                    && callable.visibility == Visibility::File
                {
                    callable.visibility = Visibility::Public;
                }
            }
            if key == value {
                // Exported under its own name.
            } else if self.declared_types.contains(&value) {
                self.export_type_alias(&key, &value, span);
            } else {
                self.hir.bindings.push(Binding::new(
                    key,
                    BindingSource::FunctionValue { target: value },
                    None,
                    self.file_span,
                    span,
                ));
            }
        }
    }

    /// Lowers a module-level `window.X = value` (any global-object name): records the global
    /// `X` as the value. A function or an object literal of functions is lowered under the
    /// name `X` (a function, or a type with static methods, as `const X = ..` would be); an
    /// identifier names the module-level value it is; another value is bound to `X`. Returns
    /// `false` (nothing recorded) when `target` is no such property or `X` is declared at
    /// module level by something else.
    pub(super) fn global_object_assignment(
        &mut self,
        target: &str,
        value: AstNode<'_>,
        span: Span,
    ) -> bool {
        let ks = self.ks;
        let Some((object, name)) = target.split_once('.') else {
            return false;
        };
        if !GLOBAL_OBJECT_NAMES.contains(&object)
            || !is_identifier_name(name)
            || self.top_level_names.contains(name)
        {
            return false;
        }
        let node = unwrap_fn(value, ks);
        let nk = node.kind_id();
        if nk == ks.identifier {
            let aliased = self.text(node).to_owned();
            self.global_object_binding(name, &aliased, span);
            return true;
        }
        if ks.is_function_value(nk) {
            self.module_callable(name.to_owned(), node, Visibility::Public);
        } else if nk == ks.object {
            let entries = self.export_entries(node);
            if !entries.is_empty()
                && entries
                    .iter()
                    .all(|entry| matches!(entry, ExportEntry::Named { key: _, value: _ }))
            {
                // `window.Api = { parse, run: runAll }`: the functions of this file it names,
                // as a module's exports are.
                self.publish_export_entries(node, span);
                self.global_object_binding(name, hir::GLOBAL_OBJECT_MODULE, span);
                return true;
            }
            if !self.lower_exported_fn_object(name, node, span, true) {
                return false;
            }
        } else {
            let source = self.value_source(node);
            self.hir.bindings.push(Binding::new(
                name.to_owned(),
                source,
                None,
                self.file_span,
                span,
            ));
        }
        self.global_object_binding(name, name, span);
        true
    }

    /// Records that this file defines the global `name` as the module-level value `value`
    /// ([`hir::GLOBAL_OBJECT_MODULE`] for the module's exports).
    fn global_object_binding(&mut self, name: &str, value: &str, span: Span) {
        self.hir.bindings.push(Binding::new(
            format!("{}{name}", hir::GLOBAL_OBJECT_BINDING_PREFIX),
            BindingSource::Alias {
                target: value.to_owned(),
            },
            None,
            self.file_span,
            span,
        ));
    }

    /// Whether `node` evaluates to the runtime's global object: `this` at module level, a
    /// global-object name, or a conditional or fallback between such
    /// (`typeof self !== "undefined" ? self : this`).
    fn is_global_object_expr(&self, node: AstNode<'_>) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        let inner = unwrap_expr(node, ks);
        let nk = inner.kind_id();
        if nk == ks.this_kw {
            return true;
        }
        if nk == ks.identifier {
            return GLOBAL_OBJECT_NAMES.contains(&self.text(inner));
        }
        if nk == ks.ternary_expression {
            let (consequence, alternative) = two_fields(inner, fs.consequence, fs.alternative);
            return consequence.is_some_and(|branch| self.is_global_object_expr(branch))
                && alternative.is_some_and(|branch| self.is_global_object_expr(branch));
        }
        if nk == ks.binary_expression {
            let (left, right) = two_fields(inner, fs.left, fs.right);
            return left.is_some_and(|side| self.is_global_object_expr(side))
                && right.is_some_and(|side| self.is_global_object_expr(side));
        }
        false
    }

    /// The object literal `func` returns: its concise body, or the last top-level
    /// `return { .. }` of its body.
    fn returned_object<'tree>(&self, func: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = self.ks;
        let body = func.child_by_field_id(self.fs.body)?;
        let value = if body.kind_id() == ks.statement_block {
            let mut last = None;
            for_each_named_child(body, |stmt| {
                if stmt.kind_id() == ks.return_statement {
                    last = stmt.named_child(0);
                }
            });
            last?
        } else {
            body
        };
        let object = unwrap_expr(value, ks);
        (object.kind_id() == ks.object).then_some(object)
    }

    /// Finds, in the UMD wrapper's body `node`, the assignments of the factory's result
    /// (`<factory>()`): to `module.exports` (`exports_module`), or to a property of the global
    /// object (`globals`).
    fn scan_factory_uses(
        &self,
        node: AstNode<'_>,
        (factory, global_params): (&str, &[&str]),
        globals: &mut Vec<String>,
        exports_module: &mut bool,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        if node.kind_id() == ks.assignment_expression
            && let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right)
            && let right_call = unwrap_expr(right, ks)
            && right_call.kind_id() == ks.call_expression
            && right_call
                .child_by_field_id(fs.function)
                .is_some_and(|func| self.text(unwrap_expr(func, ks)) == factory)
        {
            let target = self.text(left);
            if target == "module.exports" {
                *exports_module = true;
            } else if let Some((object, name)) = target.split_once('.')
                && (global_params.contains(&object) || GLOBAL_OBJECT_NAMES.contains(&object))
                && is_identifier_name(name)
            {
                globals.push(name.to_owned());
            } else {
                // Another target (`exports.x`, a local): no export of the result.
            }
            return;
        }
        if ks.is_function_value(node.kind_id()) {
            return;
        }
        for_each_named_child(node, |child| {
            self.scan_factory_uses(child, (factory, global_params), globals, exports_module);
        });
    }

    /// The entries of an exported object literal that name or hold a function.
    fn export_entries<'tree>(&self, object: AstNode<'tree>) -> Vec<ExportEntry<'tree>> {
        let ks = self.ks;
        let fs = self.fs;
        let mut entries = Vec::new();
        for_each_named_child(object, |member| {
            let mk = member.kind_id();
            if mk == ks.shorthand_property_identifier {
                let name = self.text(member).to_owned();
                entries.push(ExportEntry::Named {
                    key: name.clone(),
                    value: name,
                });
            } else if mk == ks.method_definition {
                if let Some(key) = member
                    .child_by_field_id(fs.name)
                    .filter(|key| self.is_plain_key(*key))
                {
                    entries.push(ExportEntry::Inline {
                        key: self.text(key).to_owned(),
                        func: member,
                    });
                }
            } else if mk == ks.pair
                && let (Some(key), Some(value)) = two_fields(member, fs.key, fs.value)
                && self.is_plain_key(key)
            {
                let key_text = self.text(key).to_owned();
                let inner = unwrap_fn(value, ks);
                if inner.kind_id() == ks.identifier {
                    entries.push(ExportEntry::Named {
                        key: key_text,
                        value: self.text(inner).to_owned(),
                    });
                } else if ks.is_function_value(inner.kind_id()) {
                    entries.push(ExportEntry::Inline {
                        key: key_text,
                        func: inner,
                    });
                } else {
                    // A data member exports no callable.
                }
            } else {
                // A spread or computed member: not a name of its own.
            }
        });
        entries
    }

    /// Whether the object key `key` is a plain property name (`run`, not `[k]` or `"a-b"`).
    fn is_plain_key(&self, key: AstNode<'_>) -> bool {
        let kind = key.kind_id();
        kind == self.ks.property_identifier || kind == self.ks.identifier
    }
}

/// Whether `text` is a plain JavaScript identifier.
fn is_identifier_name(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|first| first.is_alphabetic() || matches!(first, '_' | '$'))
        && chars.all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '$'))
}
