//! Cross-file typing: type expressions the extractor leaves for the whole workspace.
//!
//! # Architecture
//!
//! A file is lowered alone, and its HIR depends on nothing but its own text: that is what
//! lets the pipeline cache it by content. The type inference of [`crate::body::infer`]
//! therefore stops wherever a type depends on a declaration of another file (the type of a
//! field of an imported struct, what an imported function returns, the payload of an
//! imported enum's variant). It does not give up there. It keeps the operation it could not
//! perform as a value, an [`Op`], and goes on typing with it: the result is a *faithful
//! symbolic type expression*, exact wherever the file alone decides and symbolic wherever
//! another file has the say.
//!
//! Two kinds of text carry this to the core, both as bindings so that they travel through
//! every cache and dependency table bindings already travel through:
//!
//! - a *signature* ([`uhdiff_hir::hir::signature_binding`], module-level): the full generic
//!   type of each field, variant payload, function and method result, constant and alias a
//!   file declares, e.g. `HashMap<String,Vec<`Entry`>>`;
//! - a *receiver type* ([`uhdiff_hir::hir::receiver_type_binding`], local): the expression
//!   for the receiver of one method call, e.g. the element a `for` loop draws from the field
//!   `files` of the value a call returns.
//!
//! The core's resolver holds the whole-workspace index. When a receiver chain has no type by
//! its other means, it hands the receiver's expression back to this adapter
//! ([`finish`], behind [`uhdiff_hir::language::Adapter::finish_type`]) together with an
//! oracle that answers what only the index knows: the signature of a member of a workspace
//! type, and the signature of the callable a call site runs (the resolver's own call
//! resolution, so the type follows exactly the edge the graph shows). The std signatures of
//! [`crate::std_sigs`] are applied here, at that time, to the types the oracle supplied:
//! one table, one evaluator, whether a type was known in the file or only in the workspace.
//!
//! The alternative, a second run of the extractor over the sources once the workspace is
//! indexed, would make a file's HIR depend on other files and re-parse on every cached run.
//!
//! Nothing is guessed: an operation whose input stays unknown yields an unknown type, and
//! the call is then reported unresolved as before.
//!
//! # Text form
//!
//! ```text
//! expr := (op '|')* type
//! type := '?' | '!' | '_'                 unknown, never, unit
//!       | Name ('<' type (',' type)* '>')?  a std type by its `std_sigs` name
//!       | '`' text '`' ('~' type)?        a non-std type as the lowering spells it, with
//!                                         the std type whose methods it has
//!       | '(' type (',' type)* ')'        a tuple
//!       | '^' type                        a callable returning the type
//!       | '$' n                           the value of the n-th op
//! op   := Letter '(' fields separated by ';' ')'
//! ```

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private parts of the terms the type engine builds"
)]

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use core::mem;
use core::str::FromStr;

use uhdiff_hir::language::{FinishedType, TypeOracle};

use crate::extract::Ty;
use crate::std_sigs::{self, Ask, RTy, WsTy};

/// The leaf a signature writes for `Self` where the declaration cannot say what it is (a
/// trait's own methods, an `impl` with type parameters): the receiver of the call.
pub(crate) const SELF_LEAF: &str = "%Self";

/// The leaf a signature writes for type parameter `position` of the declaration it belongs
/// to (a struct's for its fields, an alias's for what it names, the implementing type's
/// for a method): the type argument the use is written with at that position.
pub(crate) fn param_leaf(position: usize) -> String {
    format!("%{position}")
}

/// The leaf a signature writes for callable-level type parameter `position` (a function's
/// or method's own generic parameter): unified from the call's turbofish and arguments.
pub(crate) fn fn_param_leaf(position: usize) -> String {
    format!("%F{position}")
}

/// An operation on a type that another file declares.
#[derive(Debug)]
pub(crate) enum Op {
    /// `base.name`: a field, or a tuple element by its index.
    Field(RTy, String),
    /// What a method call returns.
    Method(Invoke),
    /// The type of parameter `.2` of the closure passed as argument `.1` of a method call.
    ClosureParam(Arc<Invoke>, usize, usize),
    /// What a call by path returns: of the function, associated function or tuple variant
    /// the last segment of the path names. The [`Invoke::recv`] is the type the path before
    /// it names, if it may be one.
    Call(Invoke),
    /// The type of parameter `.2` of the closure passed as argument `.1` of a call by path
    /// (an [`Op::Call`]).
    CallParam(Arc<Invoke>, usize, usize),
    /// `base[..]`; the flag says the index is a range.
    Index(RTy, bool),
    /// `value?`.
    Try(RTy),
    /// `value.await`.
    Await(RTy),
    /// `*value`.
    Deref(RTy),
    /// What iterating the value yields.
    Item(RTy),
    /// Element `.1` of a tuple matched by a tuple pattern.
    TupleElem(RTy, usize),
    /// The element of a slice or vector matched by a slice pattern.
    SliceElem(RTy),
    /// The payload of `Some`, `Ok` or `Err`, matched by a pattern.
    Payload(RTy, &'static str),
    /// The type of the field `member` (`Variant#0`, `Variant#name`) of a variant of the
    /// enum `of`.
    Variant(RTy, String),
    /// The value itself when it is a number (an operand of arithmetic).
    Number(RTy),
}

/// A method call: its receiver, name, place and arguments.
#[derive(Debug)]
pub(crate) struct Invoke {
    /// The receiver's type.
    pub(crate) recv: RTy,
    /// The method name.
    pub(crate) name: String,
    /// Start and end byte of the call expression.
    pub(crate) span: (u32, u32),
    /// The arguments.
    pub(crate) args: Vec<Arg>,
    /// The types of the call's turbofish.
    pub(crate) turbofish: Vec<RTy>,
}

/// An argument of a deferred call.
#[derive(Debug, Default)]
pub(crate) struct Arg {
    /// Its type; a closure's is [`RTy::Func`] of what it returns.
    pub(crate) ty: RTy,
    /// Whether it is a range expression.
    pub(crate) range: bool,
    /// The function it names, when it is a path rather than a value.
    pub(crate) func: FnRef,
}

/// A function named as a call argument (`.map(Some)`, `.map(Entry::label)`).
#[derive(Debug, Default)]
pub(crate) enum FnRef {
    /// The argument names no function.
    #[default]
    None,
    /// `Some`, `Ok` or `Err`.
    Wrap(&'static str),
    /// A method of the value passed in, through a std trait (`ToString::to_string`).
    ValueMethod(String),
    /// An associated function or method of a std type (`String::as_str`).
    StdAssoc(&'static str, String),
}

/// Writes a type expression in the text form of the module docs.
#[derive(Debug, Default)]
pub(crate) struct Writer {
    /// The ops written so far, each after the ops it mentions.
    ops: Vec<String>,
    /// The index of each op written, by its address.
    seen: BTreeMap<usize, usize>,
}

impl Writer {
    /// The text of `ty` with every op it mentions.
    pub(crate) fn expr(ty: &RTy) -> String {
        let mut writer = Self::default();
        let root = writer.ty(ty);
        let mut out = String::new();
        for op in &writer.ops {
            out.push_str(op);
            out.push('|');
        }
        out.push_str(&root);
        out
    }

    /// The text of the type `ty`.
    fn ty(&mut self, ty: &RTy) -> String {
        match ty {
            RTy::Unknown => "?".to_owned(),
            RTy::Never => "!".to_owned(),
            RTy::Unit => "_".to_owned(),
            RTy::Std(name, args) if args.is_empty() => (*name).to_owned(),
            RTy::Std(name, args) => format!("{name}<{}>", self.list(args)),
            RTy::Ws(ws) => {
                let mut out = format!("`{}`", ws.ty.text.replace('`', ""));
                if !ws.args.is_empty() {
                    out.push('[');
                    out.push_str(&self.list(&ws.args));
                    out.push(']');
                }
                if !ws.view.is_unknown() {
                    out.push('~');
                    out.push_str(&self.ty(&ws.view));
                }
                out
            }
            RTy::Tuple(args) => format!("({})", self.list(args)),
            RTy::Func(ret) => format!("^{}", self.ty(ret)),
            RTy::Later(op) => {
                // The address identifies the op while this writer lives.
                let addr = Arc::as_ptr(op).addr();
                let idx = if let Some(found) = self.seen.get(&addr) {
                    *found
                } else {
                    let text = self.op(op);
                    let next = self.ops.len();
                    self.ops.push(text);
                    let _: Option<usize> = self.seen.insert(addr, next);
                    next
                };
                format!("${idx}")
            }
        }
    }

    /// The texts of `types`, comma-separated.
    fn list(&mut self, types: &[RTy]) -> String {
        types
            .iter()
            .map(|ty| self.ty(ty))
            .collect::<Vec<_>>()
            .join(",")
    }

    /// The fields of a method call.
    fn invoke(&mut self, call: &Invoke) -> String {
        let mut out = format!(
            "{};{};{};{};[{}];[",
            self.ty(&call.recv),
            call.name,
            call.span.0,
            call.span.1,
            self.list(&call.turbofish)
        );
        for (idx, arg) in call.args.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            if arg.range {
                out.push('r');
            }
            out.push_str(&self.ty(&arg.ty));
            match &arg.func {
                FnRef::None => {}
                FnRef::Wrap(name) => {
                    out.push_str("@W:");
                    out.push_str(name);
                }
                FnRef::ValueMethod(name) => {
                    out.push_str("@V:");
                    out.push_str(name);
                }
                FnRef::StdAssoc(head, name) => {
                    out.push_str("@A:");
                    out.push_str(head);
                    out.push(':');
                    out.push_str(name);
                }
            }
        }
        out.push(']');
        out
    }

    /// The text of the op `op`.
    fn op(&mut self, op: &Op) -> String {
        match op {
            Op::Field(base, name) => format!("F({};{name})", self.ty(base)),
            Op::Method(call) => format!("M({})", self.invoke(call)),
            Op::ClosureParam(call, arg, param) => {
                format!("P({arg};{param};{})", self.invoke(call))
            }
            Op::Call(call) => format!("C({})", self.invoke(call)),
            Op::CallParam(call, arg, param) => {
                format!("Q({arg};{param};{})", self.invoke(call))
            }
            Op::Index(base, by_range) => {
                format!("I({};{})", self.ty(base), u8::from(*by_range))
            }
            Op::Try(inner) => format!("T({})", self.ty(inner)),
            Op::Await(inner) => format!("A({})", self.ty(inner)),
            Op::Deref(inner) => format!("D({})", self.ty(inner)),
            Op::Item(inner) => format!("E({})", self.ty(inner)),
            Op::TupleElem(inner, idx) => format!("U({};{idx})", self.ty(inner)),
            Op::SliceElem(inner) => format!("L({})", self.ty(inner)),
            Op::Payload(inner, which) => format!("O({};{which})", self.ty(inner)),
            Op::Variant(of, member) => format!("V({};{member})", self.ty(of)),
            Op::Number(inner) => format!("N({})", self.ty(inner)),
        }
    }
}

/// Reads the text form of the module docs.
#[derive(Debug)]
struct Reader<'text> {
    /// The text.
    text: &'text str,
    /// The byte position reached.
    pos: usize,
    /// The file whose scope non-std leaves are spelled in.
    scope: u32,
    /// The ops read so far.
    ops: Vec<Arc<Op>>,
}

impl<'text> Reader<'text> {
    /// The next byte, if any.
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.pos).copied()
    }

    /// Consumes `byte` if it is next.
    fn eat(&mut self, byte: u8) -> bool {
        if self.peek() == Some(byte) {
            self.pos = self.pos.saturating_add(1);
            true
        } else {
            false
        }
    }

    /// Consumes `byte`, which must be next.
    fn expect(&mut self, byte: u8) -> Option<()> {
        self.eat(byte).then_some(())
    }

    /// Consumes the bytes up to (not including) the first of `stops`.
    fn until(&mut self, stops: &[u8]) -> &'text str {
        let rest = self.text.get(self.pos..).unwrap_or("");
        let len = rest
            .bytes()
            .position(|byte| stops.contains(&byte))
            .unwrap_or(rest.len());
        self.pos = self.pos.saturating_add(len);
        rest.get(..len).unwrap_or("")
    }

    /// Reads a decimal number.
    fn number<N>(&mut self) -> Option<N>
    where
        N: FromStr,
    {
        let start = self.pos;
        while self.peek().is_some_and(|byte| byte.is_ascii_digit()) {
            self.pos = self.pos.saturating_add(1);
        }
        self.text.get(start..self.pos)?.parse().ok()
    }

    /// Reads a comma-separated list of types up to `close`.
    fn types(&mut self, close: u8) -> Option<Vec<RTy>> {
        let mut out = Vec::new();
        if self.eat(close) {
            return Some(out);
        }
        loop {
            out.push(self.ty()?);
            if self.eat(close) {
                return Some(out);
            }
            self.expect(b',')?;
        }
    }

    /// Reads one type.
    fn ty(&mut self) -> Option<RTy> {
        let next = self.peek()?;
        match next {
            b'?' | b'!' | b'_' => {
                self.pos = self.pos.saturating_add(1);
                Some(match next {
                    b'?' => RTy::Unknown,
                    b'!' => RTy::Never,
                    _ => RTy::Unit,
                })
            }
            b'`' => {
                self.pos = self.pos.saturating_add(1);
                let text = self.until(b"`").to_owned();
                self.expect(b'`')?;
                let args = if self.eat(b'[') {
                    self.types(b']')?
                } else {
                    Vec::new()
                };
                let view = if self.eat(b'~') {
                    self.ty()?
                } else {
                    RTy::Unknown
                };
                Some(RTy::Ws(Box::new(WsTy {
                    ty: Ty {
                        text,
                        ..Ty::default()
                    },
                    local: None,
                    view,
                    scope: Some(self.scope),
                    args,
                })))
            }
            b'(' => {
                self.pos = self.pos.saturating_add(1);
                Some(RTy::Tuple(self.types(b')')?))
            }
            b'^' => {
                self.pos = self.pos.saturating_add(1);
                Some(RTy::Func(Box::new(self.ty()?)))
            }
            b'$' => {
                self.pos = self.pos.saturating_add(1);
                let idx: usize = self.number()?;
                Some(RTy::Later(Arc::clone(self.ops.get(idx)?)))
            }
            _ => {
                let name = self.until(b"<>,;()[]|@");
                let head = std_sigs::head_name(name)?;
                let args = if self.eat(b'<') {
                    self.types(b'>')?
                } else {
                    Vec::new()
                };
                Some(RTy::Std(head, args))
            }
        }
    }

    /// Reads the fields of a method call.
    fn invoke(&mut self) -> Option<Invoke> {
        let recv = self.ty()?;
        self.expect(b';')?;
        let name = self.until(b";").to_owned();
        self.expect(b';')?;
        let start = self.number()?;
        self.expect(b';')?;
        let end = self.number()?;
        self.expect(b';')?;
        self.expect(b'[')?;
        let turbofish = self.types(b']')?;
        self.expect(b';')?;
        self.expect(b'[')?;
        let mut args = Vec::new();
        if !self.eat(b']') {
            loop {
                let range = self.eat(b'r');
                let ty = self.ty()?;
                let func = if self.eat(b'@') {
                    let kind = self.peek()?;
                    self.pos = self.pos.saturating_add(1);
                    self.expect(b':')?;
                    match kind {
                        b'W' => FnRef::Wrap(match self.until(b",]") {
                            "Some" => "Some",
                            "Ok" => "Ok",
                            "Err" => "Err",
                            _ => return None,
                        }),
                        b'V' => FnRef::ValueMethod(self.until(b",]").to_owned()),
                        b'A' => {
                            let head = std_sigs::head_name(self.until(b":"))?;
                            self.expect(b':')?;
                            FnRef::StdAssoc(head, self.until(b",]").to_owned())
                        }
                        _ => return None,
                    }
                } else {
                    FnRef::None
                };
                args.push(Arg { ty, range, func });
                if self.eat(b']') {
                    break;
                }
                self.expect(b',')?;
            }
        }
        Some(Invoke {
            recv,
            name,
            span: (start, end),
            args,
            turbofish,
        })
    }

    /// Reads one op (its letter is next).
    fn op(&mut self) -> Option<Op> {
        let letter = self.peek()?;
        self.pos = self.pos.saturating_add(1);
        self.expect(b'(')?;
        let op = match letter {
            b'F' => {
                let base = self.ty()?;
                self.expect(b';')?;
                Op::Field(base, self.until(b")").to_owned())
            }
            b'M' => Op::Method(self.invoke()?),
            b'P' => {
                let arg = self.number()?;
                self.expect(b';')?;
                let param = self.number()?;
                self.expect(b';')?;
                Op::ClosureParam(Arc::new(self.invoke()?), arg, param)
            }
            b'C' => Op::Call(self.invoke()?),
            b'Q' => {
                let arg = self.number()?;
                self.expect(b';')?;
                let param = self.number()?;
                self.expect(b';')?;
                Op::CallParam(Arc::new(self.invoke()?), arg, param)
            }
            b'I' => {
                let base = self.ty()?;
                self.expect(b';')?;
                Op::Index(base, self.number::<u8>()? == 1)
            }
            b'T' => Op::Try(self.ty()?),
            b'A' => Op::Await(self.ty()?),
            b'D' => Op::Deref(self.ty()?),
            b'E' => Op::Item(self.ty()?),
            b'U' => {
                let base = self.ty()?;
                self.expect(b';')?;
                Op::TupleElem(base, self.number()?)
            }
            b'L' => Op::SliceElem(self.ty()?),
            b'O' => {
                let base = self.ty()?;
                self.expect(b';')?;
                Op::Payload(
                    base,
                    match self.until(b")") {
                        "Some" => "Some",
                        "Ok" => "Ok",
                        "Err" => "Err",
                        _ => return None,
                    },
                )
            }
            b'V' => {
                let of = self.ty()?;
                self.expect(b';')?;
                Op::Variant(of, self.until(b")").to_owned())
            }
            b'N' => Op::Number(self.ty()?),
            _ => return None,
        };
        self.expect(b')')?;
        Some(op)
    }

    /// Reads a whole expression: its ops, then its type.
    fn expr(text: &'text str, scope: u32) -> Option<RTy> {
        let mut reader = Self {
            text,
            pos: 0,
            scope,
            ops: Vec::new(),
        };
        loop {
            let is_op = reader.peek().is_some_and(|byte| byte.is_ascii_uppercase())
                && reader.text.as_bytes().get(reader.pos.saturating_add(1)) == Some(&b'(');
            if !is_op {
                break;
            }
            let op = reader.op()?;
            reader.ops.push(Arc::new(op));
            reader.expect(b'|')?;
        }
        let root = reader.ty()?;
        (reader.pos == text.len()).then_some(root)
    }
}

/// The non-std type a value of type `ty` is an instance of, through smart pointers.
fn named_through_deref(ty: &RTy) -> Option<RTy> {
    let mut current = ty.clone();
    for _ in 0_u8..4_u8 {
        if matches!(current, RTy::Ws(_)) {
            return Some(current);
        }
        current = std_sigs::deref_target(&current)?;
    }
    None
}

/// Whether `method` is a method of a range itself rather than of the iterator it is.
pub(crate) fn is_range_method(method: &str) -> bool {
    matches!(
        method,
        "contains" | "is_empty" | "start_bound" | "end_bound"
    )
}

/// Whether `method` is a method of `Cow` itself rather than of what it derefs to.
pub(crate) fn is_cow_method(method: &str) -> bool {
    matches!(
        method,
        "into_owned" | "to_mut" | "is_borrowed" | "is_owned" | "as_ref"
    )
}

/// Evaluates deferred type expressions against the workspace.
struct Eval<'oracle> {
    /// What the workspace declares.
    oracle: &'oracle mut dyn TypeOracle,
    /// The file the expression was written in.
    file: u32,
    /// The value of each op evaluated, by its address.
    memo: BTreeMap<usize, RTy>,
    /// What each aliased non-std type names, by scope and text.
    aliases: BTreeMap<(u32, String), Option<RTy>>,
    /// Operations left before the evaluation gives up.
    budget: u32,
    /// Current nesting of [`Self::force`].
    depth: u8,
}

impl Eval<'_> {
    /// `ty` with every deferred part evaluated.
    fn force(&mut self, ty: &RTy) -> RTy {
        match ty {
            RTy::Later(op) => {
                let addr = Arc::as_ptr(op).addr();
                if let Some(known) = self.memo.get(&addr) {
                    return known.clone();
                }
                if self.budget == 0 || self.depth >= 48 {
                    return RTy::Unknown;
                }
                self.budget = self.budget.saturating_sub(1);
                self.depth = self.depth.saturating_add(1);
                // An op that depends on itself is not known.
                drop(self.memo.insert(addr, RTy::Unknown));
                let value = self.op(op);
                self.depth = self.depth.saturating_sub(1);
                drop(self.memo.insert(addr, value.clone()));
                value
            }
            RTy::Std(head, args) => {
                RTy::Std(head, args.iter().map(|arg| self.force(arg)).collect())
            }
            RTy::Tuple(args) => RTy::Tuple(args.iter().map(|arg| self.force(arg)).collect()),
            RTy::Func(ret) => RTy::Func(Box::new(self.force(ret))),
            RTy::Ws(_) | RTy::Unknown | RTy::Never | RTy::Unit => ty.clone(),
        }
    }

    /// [`Self::force`], with a type alias of the workspace replaced by what it names.
    fn value(&mut self, ty: &RTy) -> RTy {
        let forced = self.force(ty);
        self.unaliased(forced, 0)
    }

    /// `ty`, or what it names when it is a type alias of the workspace.
    fn unaliased(&mut self, ty: RTy, depth: u8) -> RTy {
        let RTy::Ws(ws) = &ty else {
            return ty;
        };
        if !ws.view.is_unknown() || depth >= 4 || ws.ty.text.starts_with('%') {
            return ty;
        }
        let scope = ws.scope.unwrap_or(self.file);
        let alias_key = (scope, ws.ty.text.clone());
        let target = if let Some(known) = self.aliases.get(&alias_key) {
            known.clone()
        } else {
            let found = self
                .oracle
                .member_signature(scope, &ws.ty.text, "=")
                .and_then(|(file, text)| Reader::expr(&text, file))
                .filter(|named| !named.is_unknown());
            drop(self.aliases.insert(alias_key, found.clone()));
            found
        };
        let Some(named) = target else {
            return ty;
        };
        let written = substitute(named, None, &ws.args);
        self.unaliased(written, depth.saturating_add(1))
    }

    /// The signature of `member` of the workspace type `ty` names, as a value of type `ty`
    /// has it: with the type's arguments for its parameters.
    fn member(&mut self, ty: &WsTy, member: &str) -> Option<RTy> {
        let scope = ty.scope.unwrap_or(self.file);
        let (file, text) = self.oracle.member_signature(scope, &ty.ty.text, member)?;
        Reader::expr(&text, file).map(|stated| substitute(stated, None, &ty.args))
    }

    /// The signature `part` of the callable the call of `name` at `span` runs, with `Self`
    /// standing for `receiver` (or for the callable's owner).
    fn call_signature(
        &mut self,
        span: (u32, u32),
        name: &str,
        part: &str,
        receiver: Option<&RTy>,
    ) -> RTy {
        let Some(sig) = self.oracle.call_signature(span.0, span.1, name, part) else {
            return RTy::Unknown;
        };
        let Some(ty) = Reader::expr(&sig.text, sig.file) else {
            return RTy::Unknown;
        };
        let owner = receiver.cloned().or_else(|| {
            sig.owner.as_ref().map(|text| {
                RTy::Ws(Box::new(WsTy {
                    ty: Ty {
                        text: text.clone(),
                        ..Ty::default()
                    },
                    local: None,
                    view: RTy::Unknown,
                    scope: Some(sig.file),
                    args: Vec::new(),
                }))
            })
        });
        substitute_self(ty, owner.as_ref())
    }

    /// What a std signature asks about the deferred call `call`.
    fn answer(&mut self, call: &Invoke, ask: Ask) -> RTy {
        match ask {
            Ask::Arg(idx) => call
                .args
                .get(idx)
                .map_or(RTy::Unknown, |arg| self.value(&arg.ty)),
            Ask::IsRange(idx) => {
                if call.args.get(idx).is_some_and(|arg| arg.range) {
                    RTy::Unit
                } else {
                    RTy::Unknown
                }
            }
            Ask::Turbofish(idx) => call
                .turbofish
                .get(idx)
                .map_or(RTy::Unknown, |ty| self.value(ty)),
            Ask::Ret(idx, params) => call
                .args
                .get(idx)
                .map_or(RTy::Unknown, |arg| self.returned(arg, &params)),
        }
    }

    /// What the callable argument `arg` returns when called with values of types `params`.
    fn returned(&mut self, arg: &Arg, params: &[RTy]) -> RTy {
        let first = params.first().cloned().unwrap_or_default();
        match &arg.func {
            FnRef::None => match self.value(&arg.ty) {
                RTy::Func(ret) if !matches!(*ret, RTy::Never) => *ret,
                RTy::Func(_)
                | RTy::Unknown
                | RTy::Never
                | RTy::Unit
                | RTy::Std(..)
                | RTy::Ws(_)
                | RTy::Tuple(_)
                | RTy::Later(_) => RTy::Unknown,
            },
            FnRef::Wrap("Some") => RTy::opt(first),
            FnRef::Wrap("Ok") => RTy::res(first, RTy::Unknown),
            FnRef::Wrap("Err") => RTy::res(RTy::Unknown, first),
            FnRef::Wrap(_) => RTy::Unknown,
            FnRef::ValueMethod(name) => {
                if first.head().is_some() {
                    std_sigs::method(&first, name, &mut |_| RTy::Unknown)
                } else if name == "to_string" && matches!(first, RTy::Ws(_)) {
                    RTy::prim("String")
                } else if matches!(first, RTy::Ws(_)) {
                    first
                } else {
                    RTy::Unknown
                }
            }
            FnRef::StdAssoc(head, name) => {
                let derefs_to = matches!(
                    (first.head(), *head),
                    (Some("String"), "str") | (Some("Vec"), "slice") | (Some("PathBuf"), "Path")
                );
                if first.head() == Some(*head) || derefs_to {
                    std_sigs::method(&first, name, &mut |_| RTy::Unknown)
                } else {
                    std_sigs::assoc_fn(head, &[], name, &mut |ask| match ask {
                        Ask::Arg(0) => first.clone(),
                        Ask::Arg(_) | Ask::Ret(..) | Ask::Turbofish(_) | Ask::IsRange(_) => {
                            RTy::Unknown
                        }
                    })
                }
            }
        }
    }

    /// The type of the field `name` of a value of type `base`.
    fn field(&mut self, base: &RTy, name: &str) -> RTy {
        let mut current = self.value(base);
        for _ in 0_u8..4_u8 {
            if let (RTy::Tuple(_), Ok(idx)) = (&current, name.parse::<usize>()) {
                return current.arg(idx);
            }
            let public = std_sigs::field(&current, name);
            if !public.is_unknown() && !matches!(current, RTy::Ws(_)) {
                return public;
            }
            if let RTy::Ws(ws) = &current {
                return self.member(ws, name).unwrap_or_default();
            }
            match std_sigs::deref_target(&current) {
                Some(next) => current = self.unaliased(next, 0),
                None => break,
            }
        }
        RTy::Unknown
    }

    /// Solves callable-level `%F<k>` type parameters for `call` from its turbofish and
    /// arguments, skipping `skip_arg` (the closure whose parameter is currently being typed).
    fn solve_call_fn_params(
        &mut self,
        call: &Invoke,
        receiver: Option<&RTy>,
        by_path: bool,
        skip_arg: Option<usize>,
    ) -> BTreeMap<usize, Option<RTy>> {
        let mut bindings = BTreeMap::new();
        for (idx, tf) in call.turbofish.iter().enumerate() {
            let val = self.value(tf);
            if !val.is_unknown() {
                drop(bindings.insert(idx, Some(val)));
            }
        }
        // Pass 1: unify non-callable arguments first so sibling arguments fix closure params;
        // Pass 2: unify callable arguments (closures / fn-refs) whose returns may fix `%F<k>`.
        for want_callable in [false, true] {
            for (arg_idx, arg) in call.args.iter().enumerate() {
                if Some(arg_idx) == skip_arg {
                    continue;
                }
                let is_callable =
                    !matches!(arg.func, FnRef::None) || matches!(arg.ty, RTy::Func(_));
                if is_callable != want_callable {
                    continue;
                }
                let Some(param_idx) = arg_idx.checked_sub(usize::from(by_path)) else {
                    continue;
                };
                let pat =
                    self.call_signature(call.span, &call.name, &format!("p{param_idx}"), receiver);
                if pat.is_unknown() || !has_fn_params(&pat) {
                    continue;
                }
                let actual = if matches!(arg.func, FnRef::None) {
                    self.value(&arg.ty)
                } else if matches!(&pat, RTy::Func(_)) {
                    let ret = self.returned(arg, &[]);
                    if ret.is_unknown() {
                        RTy::Unknown
                    } else {
                        RTy::Func(Box::new(ret))
                    }
                } else {
                    RTy::Unknown
                };
                unify_rty(&pat, &actual, &mut bindings);
            }
        }
        bindings
    }

    /// What the deferred method call `call` returns.
    fn method(&mut self, call: &Invoke) -> RTy {
        let recv = self.value(&call.recv);
        if recv.is_unknown() {
            return RTy::Unknown;
        }
        let known = std_sigs::method(&recv, &call.name, &mut |ask| self.answer(call, ask));
        if !known.is_unknown() {
            return known;
        }
        named_through_deref(&recv).map_or(RTy::Unknown, |named| {
            let returned = self.call_signature(call.span, &call.name, "", Some(&named));
            if has_fn_params(&returned) {
                let subst = self.solve_call_fn_params(call, Some(&named), false, None);
                substitute_fn_params(returned, &subst)
            } else {
                returned
            }
        })
    }

    /// The type of a parameter of a closure passed to the deferred method call `call`.
    fn closure_param(&mut self, call: &Invoke, arg: usize, param: usize) -> RTy {
        let recv = self.value(&call.recv);
        if recv.is_unknown() {
            return RTy::Unknown;
        }
        if let Some(types) =
            std_sigs::closure_params(&recv, &call.name, arg, &mut |ask| self.answer(call, ask))
        {
            return types.get(param).cloned().unwrap_or_default();
        }
        let Some(named) = named_through_deref(&recv) else {
            return RTy::Unknown;
        };
        let part = arg.to_string();
        match self.call_signature(call.span, &call.name, &part, Some(&named)) {
            RTy::Tuple(types) => {
                let elem = types.get(param).cloned().unwrap_or_default();
                if has_fn_params(&elem) {
                    let subst = self.solve_call_fn_params(call, Some(&named), false, Some(arg));
                    substitute_fn_params(elem, &subst)
                } else {
                    elem
                }
            }
            RTy::Unknown
            | RTy::Never
            | RTy::Unit
            | RTy::Std(..)
            | RTy::Ws(_)
            | RTy::Func(_)
            | RTy::Later(_) => RTy::Unknown,
        }
    }

    /// The value of the op `op`.
    #[expect(clippy::too_many_lines, reason = "one arm per kind of op")]
    fn op(&mut self, op: &Op) -> RTy {
        match op {
            Op::Field(base, name) => self.field(base, name),
            Op::Method(call) => self.method(call),
            Op::ClosureParam(call, arg, param) => self.closure_param(call, *arg, *param),
            Op::Call(call) => {
                let (span, name) = (&call.span, call.name.as_str());
                let owner_ty = self.value(&call.recv);
                // An associated function of a std type reached through a workspace alias
                // (`FxHashMap::default()`).
                if let Some(head) = owner_ty.head() {
                    let type_args: Vec<RTy> = (0..2).map(|idx| owner_ty.arg(idx)).collect();
                    return std_sigs::assoc_fn(head, &type_args, name, &mut |ask| {
                        self.answer(call, ask)
                    });
                }
                let named = matches!(owner_ty, RTy::Ws(_)).then_some(&owner_ty);
                let returned = self.call_signature(*span, name, "", named);
                if !returned.is_unknown() {
                    if has_fn_params(&returned) {
                        let by_path = self
                            .oracle
                            .call_signature(span.0, span.1, name, "self")
                            .is_some();
                        let subst = self.solve_call_fn_params(call, named, by_path, None);
                        return substitute_fn_params(returned, &subst);
                    }
                    return returned;
                }
                // `Node::Call(entry)`: a tuple variant of the enum the path names.
                if let RTy::Ws(ws) = &owner_ty {
                    let scope = ws.scope.unwrap_or(self.file);
                    let payload = format!("{name}#0");
                    if self
                        .oracle
                        .member_signature(scope, &ws.ty.text, &payload)
                        .is_some()
                    {
                        return owner_ty;
                    }
                }
                RTy::Unknown
            }
            Op::CallParam(call, arg, param) => {
                let (span, name) = (&call.span, call.name.as_str());
                let owner_ty = self.value(&call.recv);
                let named = matches!(owner_ty, RTy::Ws(_)).then_some(&owner_ty);
                // A method called by path takes its receiver as the first argument.
                let by_path = self
                    .oracle
                    .call_signature(span.0, span.1, name, "self")
                    .is_some();
                let Some(position) = arg.checked_sub(usize::from(by_path)) else {
                    return RTy::Unknown;
                };
                match self.call_signature(*span, name, &position.to_string(), named) {
                    RTy::Tuple(types) => {
                        let elem = types.get(*param).cloned().unwrap_or_default();
                        if has_fn_params(&elem) {
                            let subst = self.solve_call_fn_params(call, named, by_path, Some(*arg));
                            substitute_fn_params(elem, &subst)
                        } else {
                            elem
                        }
                    }
                    RTy::Unknown
                    | RTy::Never
                    | RTy::Unit
                    | RTy::Std(..)
                    | RTy::Ws(_)
                    | RTy::Func(_)
                    | RTy::Later(_) => RTy::Unknown,
                }
            }
            Op::Index(base, by_range) => {
                let mut current = self.value(base);
                for _ in 0_u8..4_u8 {
                    match current.head() {
                        Some("Vec" | "slice") if *by_range => {
                            return RTy::slice(current.arg(0));
                        }
                        Some("String" | "str") if *by_range => return RTy::prim("str"),
                        Some("Vec" | "VecDeque" | "slice") => return current.arg(0),
                        Some("HashMap" | "BTreeMap") => return current.arg(1),
                        _ => {}
                    }
                    match std_sigs::deref_target(&current) {
                        Some(next) => current = self.unaliased(next, 0),
                        None => break,
                    }
                }
                RTy::Unknown
            }
            Op::Try(inner) => {
                let value = self.value(inner);
                if matches!(value.head(), Some("Option" | "Result")) {
                    value.arg(0)
                } else {
                    RTy::Unknown
                }
            }
            Op::Await(inner) => {
                let value = self.value(inner);
                if value.head() == Some("Future") {
                    value.arg(0)
                } else {
                    RTy::Unknown
                }
            }
            Op::Deref(inner) => {
                let value = self.value(inner);
                std_sigs::deref_target(&value).unwrap_or(value)
            }
            Op::Item(inner) => {
                let value = self.value(inner);
                std_sigs::item_of(&value)
            }
            Op::TupleElem(inner, idx) => match self.value(inner) {
                RTy::Tuple(elems) => elems.get(*idx).cloned().unwrap_or_default(),
                RTy::Unknown
                | RTy::Never
                | RTy::Unit
                | RTy::Std(..)
                | RTy::Ws(_)
                | RTy::Func(_)
                | RTy::Later(_) => RTy::Unknown,
            },
            Op::SliceElem(inner) => {
                let value = self.value(inner);
                if matches!(value.head(), Some("Vec" | "slice")) {
                    value.arg(0)
                } else {
                    RTy::Unknown
                }
            }
            Op::Payload(inner, which) => {
                let value = self.value(inner);
                match (*which, value.head()) {
                    ("Some", Some("Option")) | ("Ok", Some("Result")) => value.arg(0),
                    ("Err", Some("Result")) => value.arg(1),
                    _ => RTy::Unknown,
                }
            }
            Op::Variant(of, member) => {
                let matched = self.value(of);
                // `Entry::Occupied(slot)` / `Entry::Vacant(slot)` of a map's `entry(key)`.
                if matched.head() == Some("Entry") && !matches!(matched, RTy::Ws(_)) {
                    let slot = match member.as_str() {
                        "Occupied#0" => "OccupiedEntry",
                        "Vacant#0" => "VacantEntry",
                        _ => return RTy::Unknown,
                    };
                    return RTy::std(slot, vec![matched.arg(0), matched.arg(1)]);
                }
                let Some(RTy::Ws(ws)) = named_through_deref(&matched) else {
                    return RTy::Unknown;
                };
                // `Variant#member` of an enum; a struct has the member itself.
                let plain = member.split_once('#').map_or("", |(_, field)| field);
                self.member(&ws, member)
                    .or_else(|| self.member(&ws, plain))
                    .unwrap_or_default()
            }
            Op::Number(inner) => {
                let value = self.value(inner);
                let numeric = matches!(&value, RTy::Std(name, _) if std_sigs::is_int(name) || matches!(*name, "f32" | "f64"));
                if numeric { value } else { RTy::Unknown }
            }
        }
    }

    /// The type the core resolves a receiver of type `ty` by, as the lowering spells it.
    fn finished(&mut self, ty: &RTy, depth: u8) -> Option<FinishedType> {
        if depth > 6 {
            return None;
        }
        let file = self.file;
        let std = |text: String| Some(FinishedType::Named { file, text });
        match ty {
            RTy::Ws(ws) => (!ws.ty.text.starts_with('%') && !ws.ty.text.is_empty()).then(|| {
                FinishedType::Named {
                    file: ws.scope.unwrap_or(file),
                    text: ws.ty.text.clone(),
                }
            }),
            RTy::Std(head, args) => {
                let first = args.first().map(|arg| self.unaliased(arg.clone(), 0));
                match *head {
                    "Future" => None,
                    "Cow" | "Ref" | "RefMut" | "MutexGuard" | "RwLockReadGuard"
                    | "RwLockWriteGuard" | "LazyLock" => {
                        self.finished(&first?, depth.saturating_add(1))
                    }
                    "Box" | "Rc" | "Arc" | "Pin" => {
                        match self.finished(&first?, depth.saturating_add(1))? {
                            FinishedType::Named { file: at, text }
                                if !text.starts_with("func(") && !text.contains(['<', '#']) =>
                            {
                                Some(FinishedType::Named {
                                    file: at,
                                    text: format!("{head}<{text}>"),
                                })
                            }
                            inner @ (FinishedType::Named { file: _, text: _ }
                            | FinishedType::Library(_)) => Some(inner),
                        }
                    }
                    // By its std name, never by a text the asking file may give another
                    // meaning (`use anyhow::Result;`).
                    "Vec" | "Option" | "Result" | "slice" | "String" | "pointer" => {
                        Some(FinishedType::Library((*head).to_owned()))
                    }
                    "Iterator" | "Peekable" => std(format!("core.{head}#ext")),
                    _ if std_sigs::primitive(head).is_some() => {
                        Some(FinishedType::Library((*head).to_owned()))
                    }
                    _ => std(format!("std.{head}#ext")),
                }
            }
            RTy::Unknown
            | RTy::Never
            | RTy::Unit
            | RTy::Tuple(_)
            | RTy::Func(_)
            | RTy::Later(_) => None,
        }
    }
}

/// `ty` with the [`SELF_LEAF`] replaced by `owner`; unknown when it has such a leaf and
/// there is no owner.
fn substitute_self(ty: RTy, owner: Option<&RTy>) -> RTy {
    let args: &[RTy] = match owner {
        Some(RTy::Ws(ws)) => &ws.args,
        Some(RTy::Std(_, args)) => args,
        Some(
            RTy::Unknown | RTy::Never | RTy::Unit | RTy::Tuple(_) | RTy::Func(_) | RTy::Later(_),
        )
        | None => &[],
    };
    substitute(ty, owner, args)
}

/// `ty`, a signature, as a use sees it: the [`SELF_LEAF`] replaced by `owner`, and each
/// [`param_leaf`] by the type argument at its position in `args`. A leaf nothing stands for
/// is unknown.
fn substitute(ty: RTy, owner: Option<&RTy>, args: &[RTy]) -> RTy {
    let each = |parts: Vec<RTy>| -> Vec<RTy> {
        parts
            .into_iter()
            .map(|part| substitute(part, owner, args))
            .collect()
    };
    match ty {
        RTy::Ws(ws) if ws.ty.text == SELF_LEAF => owner.cloned().unwrap_or_default(),
        RTy::Ws(ws) if ws.ty.text.starts_with("%F") => RTy::Ws(ws),
        RTy::Ws(ws) if ws.ty.text.starts_with('%') => ws
            .ty
            .text
            .get(1..)
            .and_then(|position| position.parse::<usize>().ok())
            .and_then(|position| args.get(position).cloned())
            .unwrap_or_default(),
        RTy::Ws(mut ws) => {
            ws.args = each(mem::take(&mut ws.args));
            ws.view = substitute(mem::take(&mut ws.view), owner, args);
            RTy::Ws(ws)
        }
        RTy::Std(head, parts) => RTy::Std(head, each(parts)),
        RTy::Tuple(parts) => RTy::Tuple(each(parts)),
        RTy::Func(ret) => RTy::Func(Box::new(substitute(*ret, owner, args))),
        other @ (RTy::Unknown | RTy::Never | RTy::Unit | RTy::Later(_)) => other,
    }
}

/// Whether `ty` mentions any callable-level `%F<k>` parameter leaf.
fn has_fn_params(ty: &RTy) -> bool {
    match ty {
        RTy::Ws(ws) => {
            ws.ty.text.starts_with("%F")
                || ws.args.iter().any(has_fn_params)
                || has_fn_params(&ws.view)
        }
        RTy::Std(_, parts) | RTy::Tuple(parts) => parts.iter().any(has_fn_params),
        RTy::Func(ret) => has_fn_params(ret),
        RTy::Unknown | RTy::Never | RTy::Unit | RTy::Later(_) => false,
    }
}

/// Replaces `%F<k>` leaves in `ty` using `subst`; an unsolved parameter becomes `Unknown`.
fn substitute_fn_params(ty: RTy, subst: &BTreeMap<usize, Option<RTy>>) -> RTy {
    let each = |parts: Vec<RTy>| -> Vec<RTy> {
        parts
            .into_iter()
            .map(|part| substitute_fn_params(part, subst))
            .collect()
    };
    match ty {
        RTy::Ws(ws) if ws.ty.text.starts_with("%F") => ws
            .ty
            .text
            .get(2..)
            .and_then(|pos| pos.parse::<usize>().ok())
            .and_then(|pos| subst.get(&pos).and_then(Option::as_ref).cloned())
            .unwrap_or_default(),
        RTy::Ws(mut ws) => {
            ws.args = each(mem::take(&mut ws.args));
            ws.view = substitute_fn_params(mem::take(&mut ws.view), subst);
            RTy::Ws(ws)
        }
        RTy::Std(head, parts) => RTy::Std(head, each(parts)),
        RTy::Tuple(parts) => RTy::Tuple(each(parts)),
        RTy::Func(ret) => RTy::Func(Box::new(substitute_fn_params(*ret, subst))),
        other @ (RTy::Unknown | RTy::Never | RTy::Unit | RTy::Later(_)) => other,
    }
}

/// Structural compatibility check across files (ignoring `WsTy::scope` file-id differences).
fn rty_compatible(left: &RTy, right: &RTy) -> bool {
    match (left, right) {
        (RTy::Ws(lhs), RTy::Ws(rhs)) => {
            lhs.ty.text == rhs.ty.text
                && lhs.args.len() == rhs.args.len()
                && lhs
                    .args
                    .iter()
                    .zip(&rhs.args)
                    .all(|(x, y)| rty_compatible(x, y))
        }
        (RTy::Std(ha, aa), RTy::Std(hb, ab)) => {
            ha == hb
                && aa.len() == ab.len()
                && aa
                    .iter()
                    .zip(ab)
                    .all(|(x, y)| x.is_unknown() || y.is_unknown() || rty_compatible(x, y))
        }
        (RTy::Tuple(aa), RTy::Tuple(ab)) => {
            aa.len() == ab.len() && aa.iter().zip(ab).all(|(x, y)| rty_compatible(x, y))
        }
        (RTy::Func(ra), RTy::Func(rb)) => rty_compatible(ra, rb),
        (RTy::Unknown, RTy::Unknown) | (RTy::Never, RTy::Never) | (RTy::Unit, RTy::Unit) => true,
        (
            RTy::Ws(_)
            | RTy::Std(..)
            | RTy::Tuple(_)
            | RTy::Func(_)
            | RTy::Unknown
            | RTy::Never
            | RTy::Unit
            | RTy::Later(_),
            _,
        ) => false,
    }
}

/// Unifies a parameter pattern `pattern` containing `%F<k>` against a concrete `actual` type.
fn unify_rty(pattern: &RTy, actual: &RTy, bindings: &mut BTreeMap<usize, Option<RTy>>) {
    if actual.is_unknown() {
        return;
    }
    match pattern {
        RTy::Ws(ws) if ws.ty.text.starts_with("%F") => {
            if let Some(idx) = ws
                .ty
                .text
                .get(2..)
                .and_then(|pos| pos.parse::<usize>().ok())
            {
                match bindings.get(&idx) {
                    None => {
                        drop(bindings.insert(idx, Some(actual.clone())));
                    }
                    Some(Some(prev)) if !rty_compatible(prev, actual) => {
                        drop(bindings.insert(idx, None));
                    }
                    Some(Some(_) | None) => {}
                }
            }
        }
        RTy::Ws(p_ws) => {
            if let RTy::Ws(a_ws) = actual
                && !p_ws.args.is_empty()
                && p_ws.args.len() == a_ws.args.len()
                && (p_ws.ty.text == a_ws.ty.text
                    || p_ws.ty.text.rsplit('.').next() == a_ws.ty.text.rsplit('.').next())
            {
                for (pat_arg, act_arg) in p_ws.args.iter().zip(&a_ws.args) {
                    unify_rty(pat_arg, act_arg, bindings);
                }
            }
        }
        RTy::Std(p_head, p_args) => {
            if let RTy::Std(a_head, a_args) = actual
                && p_head == a_head
            {
                for (pat_arg, act_arg) in p_args.iter().zip(a_args) {
                    unify_rty(pat_arg, act_arg, bindings);
                }
            }
        }
        RTy::Tuple(p_elems) => {
            if let RTy::Tuple(a_elems) = actual
                && p_elems.len() == a_elems.len()
            {
                for (pat_elem, act_elem) in p_elems.iter().zip(a_elems) {
                    unify_rty(pat_elem, act_elem, bindings);
                }
            }
        }
        RTy::Func(p_ret) => {
            if let RTy::Func(a_ret) = actual {
                unify_rty(p_ret, a_ret, bindings);
            }
        }
        RTy::Unknown | RTy::Never | RTy::Unit | RTy::Later(_) => {}
    }
}

/// The type of the receiver `expr` (a [`uhdiff_hir::hir::receiver_type_binding`] of the
/// file numbered `file`) of a call of the method `callee`, finished with what `oracle`
/// says the workspace declares.
pub(crate) fn finish(
    expr: &str,
    callee: &str,
    file: u32,
    oracle: &mut dyn TypeOracle,
) -> Option<FinishedType> {
    let root = Reader::expr(expr, file)?;
    let mut eval = Eval {
        oracle,
        file,
        memo: BTreeMap::new(),
        aliases: BTreeMap::new(),
        budget: 512,
        depth: 0,
    };
    // Whose methods the value has is what is asked: the type's head says, whatever is
    // known of its arguments (a smart pointer's pointee, which `finished` requires).
    let mut ty = eval.value(&root);
    let is_range =
        matches!(ty.head(), Some("Range" | "RangeInclusive")) && !matches!(ty, RTy::Ws(_));
    if is_range && !is_range_method(callee) {
        ty = RTy::iter(ty.arg(0));
    }
    if ty.head() == Some("Cow") && !matches!(ty, RTy::Ws(_)) && is_cow_method(callee) {
        return Some(FinishedType::Named {
            file,
            text: "std.Cow#ext".to_owned(),
        });
    }
    eval.finished(&ty, 0)
}

#[cfg(test)]
mod tests {
    use alloc::sync::Arc;

    use uhdiff_hir::language::{CallSignature, FinishedType, TypeOracle};

    use super::{Invoke, Op, Reader, Writer, finish};
    use crate::std_sigs::RTy;

    /// An oracle over one fixed set of signatures.
    struct Fixed;

    impl TypeOracle for Fixed {
        fn member_signature(
            &mut self,
            _file: u32,
            ty: &str,
            member: &str,
        ) -> Option<(u32, String)> {
            match (ty, member) {
                ("Index", "files") => Some((7, "Vec<`Entry`>".to_owned())),
                ("Table", "=") => Some((7, "HashMap<String,`Entry`>".to_owned())),
                _ => None,
            }
        }

        fn call_signature(
            &mut self,
            start: u32,
            _end: u32,
            callee: &str,
            part: &str,
        ) -> Option<CallSignature> {
            (start == 10 && callee == "build" && part.is_empty()).then(|| CallSignature {
                file: 7,
                text: "`Index`".to_owned(),
                owner: None,
            })
        }
    }

    /// A non-std leaf of the file being lowered.
    fn leaf(text: &str) -> RTy {
        Reader::expr(&format!("`{text}`"), 0).unwrap_or_default()
    }

    #[test]
    fn text_form_round_trips() {
        let field = RTy::Later(Arc::new(Op::Field(leaf("Index"), "files".to_owned())));
        let call = Invoke {
            recv: field.clone(),
            name: "first".to_owned(),
            span: (3, 9),
            args: Vec::new(),
            turbofish: Vec::new(),
        };
        let ty = RTy::Tuple(vec![field, RTy::Later(Arc::new(Op::Method(call)))]);
        let text = Writer::expr(&ty);
        assert_eq!(text, "F(`Index`;files)|M($0;first;3;9;[];[])|($0,$1)");
        let read = Reader::expr(&text, 0).map(|back| Writer::expr(&back));
        assert_eq!(read.as_deref(), Some(text.as_str()));
        assert!(Reader::expr("Vec<`Entry`", 0).is_none());
        assert!(Reader::expr("NoSuchStdType", 0).is_none());
    }

    #[test]
    fn finishes_a_chain_through_another_files_declarations() {
        // `build().files.first().unwrap()` then a method: an `Entry` of file 7.
        let expr = "C(?;build;10;17;[];[])|F($0;files)|M($1;first;10;30;[];[])|M($2;unwrap;10;39;[];[])|$3";
        assert_eq!(
            finish(expr, "label", 0, &mut Fixed),
            Some(FinishedType::Named {
                file: 7,
                text: "Entry".to_owned()
            })
        );
        // The vector itself is std's, whichever file declared the field.
        assert_eq!(
            finish(
                "C(?;build;10;17;[];[])|F($0;files)|$1",
                "len",
                0,
                &mut Fixed
            ),
            Some(FinishedType::Library("Vec".to_owned()))
        );
        // A raw pointer to it has a pointer's methods, not the vector's.
        assert_eq!(
            finish("pointer<Vec<`Entry`>>", "add", 0, &mut Fixed),
            Some(FinishedType::Library("pointer".to_owned()))
        );
        // An alias is the type it names.
        assert_eq!(
            finish(
                "M(`Table`;get;1;2;[];[str])|T($0)|$1",
                "label",
                0,
                &mut Fixed
            ),
            Some(FinishedType::Named {
                file: 7,
                text: "Entry".to_owned()
            })
        );
        // A field nothing declares leaves the type unknown.
        assert_eq!(finish("F(`Index`;nope)|$0", "len", 0, &mut Fixed), None);
    }
}
