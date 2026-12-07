//! Extracts packages, imports, messages, enums, and RPC services from `.proto` files
//! into the language-agnostic [`hir::File`].
//!
//! The source is tokenized (comments, strings and multi-line statements handled), then
//! parsed with a small recursive-descent parser. Nested messages and enums are named by
//! their dotted path inside the file (`Outer.Inner`), matching protobuf's scoping. Type
//! references are resolved against the file's own declarations using protobuf scope
//! rules, so the core's short-name type matching only ever sees names that can denote
//! the intended declaration.

use alloc::collections::BTreeSet;
use core::mem;

use uhdiff_hir::hir::{self, Callable, CallableKind, Field, Import, Param, TypeDecl, TypeKind};
use uhdiff_hir::parse::treesitter::Span;

use crate::generated;

/// Scalar value types: never references to declared types (sorted for binary search).
const SCALARS: &[&str] = &[
    "bool", "bytes", "double", "fixed32", "fixed64", "float", "int32", "int64", "sfixed32",
    "sfixed64", "sint32", "sint64", "string", "uint32", "uint64",
];

/// Returns `true` if `name` is a protobuf scalar value type.
fn is_scalar(name: &str) -> bool {
    SCALARS.binary_search(&name).is_ok()
}

/// Package prefixes of the protobuf well-known types, which live outside the workspace.
const WELL_KNOWN_PACKAGES: &[&str] = &["google.protobuf."];

/// Placeholder span for items without a starting token.
const EMPTY_SPAN: Span = Span::new(0, 0, 0, 0);

/// Lexical class of a token.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    /// Identifier, possibly dotted (`foo.bar.Baz`, `.pkg.Type`).
    Ident,
    /// Quoted string literal; `text` excludes the quotes.
    Str,
    /// Single punctuation character.
    Punct,
    /// Numbers and anything else.
    Other,
}

/// One token with its position.
#[derive(Debug, Clone, Copy)]
struct Token<'src> {
    /// Token text.
    text: &'src str,
    /// Token class.
    kind: TokKind,
    /// 1-based line of the token start.
    line: u32,
    /// Byte offset of the token start.
    start: u32,
    /// Byte offset just past the token end.
    end: u32,
}

/// Converts a byte offset to `u32`, saturating.
fn offset(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

/// Skips a `/* ... */` comment starting at `pos`; returns the new position and line.
fn skip_block_comment(bytes: &[u8], start: usize, start_line: u32) -> (usize, u32) {
    let mut pos = start.saturating_add(2);
    let mut line = start_line;
    while let Some(&ch) = bytes.get(pos) {
        if ch == b'*' && bytes.get(pos.saturating_add(1)) == Some(&b'/') {
            return (pos.saturating_add(2), line);
        }
        if ch == b'\n' {
            line = line.saturating_add(1);
        }
        pos = pos.saturating_add(1);
    }
    (pos, line)
}

/// Skips a quoted string starting at `start`; returns the position past the closing quote.
fn skip_string(bytes: &[u8], start: usize, start_line: u32) -> (usize, u32) {
    let quote = bytes.get(start).copied();
    let mut pos = start.saturating_add(1);
    let mut line = start_line;
    while let Some(&ch) = bytes.get(pos) {
        if ch == b'\\' {
            pos = pos.saturating_add(2);
            continue;
        }
        if ch == b'\n' {
            line = line.saturating_add(1);
        }
        pos = pos.saturating_add(1);
        if Some(ch) == quote {
            break;
        }
    }
    (pos, line)
}

/// Splits `.proto` source into tokens, dropping whitespace and comments.
fn tokenize(source: &str) -> Vec<Token<'_>> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::with_capacity(bytes.len() >> 3_usize);
    let mut pos = 0_usize;
    let mut line = 1_u32;
    while let Some(&byte) = bytes.get(pos) {
        let next = bytes.get(pos.saturating_add(1)).copied();
        if byte == b'\n' {
            line = line.saturating_add(1);
            pos = pos.saturating_add(1);
        } else if byte.is_ascii_whitespace() {
            pos = pos.saturating_add(1);
        } else if byte == b'/' && next == Some(b'/') {
            while bytes.get(pos).is_some_and(|&ch| ch != b'\n') {
                pos = pos.saturating_add(1);
            }
        } else if byte == b'/' && next == Some(b'*') {
            (pos, line) = skip_block_comment(bytes, pos, line);
        } else if byte == b'"' || byte == b'\'' {
            let start = pos;
            (pos, line) = skip_string(bytes, pos, line);
            let text = source
                .get(start.saturating_add(1)..pos.saturating_sub(1))
                .unwrap_or("");
            tokens.push(Token {
                text,
                kind: TokKind::Str,
                line,
                start: offset(start),
                end: offset(pos),
            });
        } else if byte.is_ascii_alphabetic()
            || byte == b'_'
            || (byte == b'.' && next.is_some_and(|ch| ch.is_ascii_alphabetic() || ch == b'_'))
        {
            let start = pos;
            while bytes
                .get(pos)
                .is_some_and(|&ch| ch.is_ascii_alphanumeric() || ch == b'_' || ch == b'.')
            {
                pos = pos.saturating_add(1);
            }
            tokens.push(Token {
                text: source.get(start..pos).unwrap_or(""),
                kind: TokKind::Ident,
                line,
                start: offset(start),
                end: offset(pos),
            });
        } else if byte.is_ascii_digit() {
            let start = pos;
            while bytes
                .get(pos)
                .is_some_and(|&ch| ch.is_ascii_alphanumeric() || ch == b'.')
            {
                pos = pos.saturating_add(1);
            }
            tokens.push(Token {
                text: source.get(start..pos).unwrap_or(""),
                kind: TokKind::Other,
                line,
                start: offset(start),
                end: offset(pos),
            });
        } else {
            let width = source
                .get(pos..)
                .and_then(|rest| rest.chars().next())
                .map_or(1, char::len_utf8);
            let end = pos.saturating_add(width);
            tokens.push(Token {
                text: source.get(pos..end).unwrap_or(""),
                kind: TokKind::Punct,
                line,
                start: offset(pos),
                end: offset(end),
            });
            pos = end;
        }
    }
    tokens
}

/// Where a parsed type reference has to be written back after resolution.
#[derive(Debug, Clone, Copy)]
enum RefSlot {
    /// `hir.types[type_idx].fields[field_idx]`.
    Field {
        /// Index of the owning type declaration.
        type_idx: usize,
        /// Index of the field in that declaration.
        field_idx: usize,
        /// Whether the field is a `map<K, V>` (only the value type is a reference).
        map_key: Option<usize>,
    },
}

/// A type reference awaiting resolution against the file's declarations.
#[derive(Debug, Clone)]
struct PendingRef<'src> {
    /// Type text as written (`Foo`, `Outer.Inner`, `.pkg.Foo`).
    raw: &'src str,
    /// Declaration path of the scope the reference appears in.
    scope: Vec<String>,
    /// Destination of the resolved name.
    slot: RefSlot,
}

/// Recursive-descent parser over the token stream.
#[derive(Debug)]
struct Parser<'src> {
    /// All tokens of the file.
    tokens: Vec<Token<'src>>,
    /// Index of the next token.
    pos: usize,
    /// HIR under construction.
    hir: hir::File,
    /// Dotted paths of every message and enum declared in the file.
    decls: BTreeSet<String>,
    /// References to resolve once every declaration is known.
    pending: Vec<PendingRef<'src>>,
    /// `map<K, V>` key types, indexed by [`RefSlot::Field::map_key`].
    map_keys: Vec<&'src str>,
    /// File-level `option name = value;` statements.
    options: generated::Options,
    /// Every rpc parsed, with its streaming kind.
    rpcs: Vec<generated::Rpc>,
    /// Enumerator names per enum dotted path, for Go enum constant modeling.
    enum_values: Vec<(String, Vec<String>)>,
    /// `(enclosing_message_path, field_name)` for fields inside a `oneof`.
    oneofs: Vec<(String, String)>,
}

/// Parses `.proto` source text directly into a [`hir::File`].
#[must_use]
pub fn file(source: &str) -> hir::File {
    let mut parser = Parser {
        tokens: tokenize(source),
        pos: 0,
        hir: hir::File::default(),
        decls: BTreeSet::new(),
        pending: Vec::new(),
        map_keys: Vec::new(),
        options: generated::Options::new(),
        rpcs: Vec::new(),
        enum_values: Vec::new(),
        oneofs: Vec::new(),
    };
    parser.parse_top_level();
    parser.resolve_pending();
    parser.hir.generated = generated::names_with_members(
        &parser.hir,
        &parser.options,
        &parser.rpcs,
        &parser.enum_values,
        &parser.oneofs,
    );
    parser.hir
}

impl<'src> Parser<'src> {
    /// Returns the token `ahead` positions past the cursor.
    fn peek_at(&self, ahead: usize) -> Option<Token<'src>> {
        self.tokens.get(self.pos.saturating_add(ahead)).copied()
    }

    /// Returns the current token.
    fn peek(&self) -> Option<Token<'src>> {
        self.peek_at(0)
    }

    /// Returns whether the current token has text `text`.
    fn at(&self, text: &str) -> bool {
        self.peek().is_some_and(|tok| tok.text == text)
    }

    /// Consumes and returns the current token.
    fn bump(&mut self) -> Option<Token<'src>> {
        let tok = self.peek();
        if tok.is_some() {
            self.pos = self.pos.saturating_add(1);
        }
        tok
    }

    /// Consumes the current token if its text is `text`.
    fn eat(&mut self, text: &str) -> bool {
        let matched = self.at(text);
        if matched {
            self.pos = self.pos.saturating_add(1);
        }
        matched
    }

    /// Consumes the current token if it is an identifier.
    fn ident(&mut self) -> Option<Token<'src>> {
        let tok = self.peek().filter(|tok| tok.kind == TokKind::Ident)?;
        self.pos = self.pos.saturating_add(1);
        Some(tok)
    }

    /// Span from token `first` to the token just before the cursor.
    fn span_from(&self, first: Token<'_>) -> Span {
        let last = self
            .pos
            .checked_sub(1)
            .and_then(|idx| self.tokens.get(idx))
            .copied()
            .unwrap_or(first);
        Span::new(first.line, last.line.max(first.line), first.start, last.end)
    }

    /// Skips one statement: up to and including `;`, or through one balanced `{}` block.
    /// Stops before an unbalanced `}` so the enclosing block can close.
    fn skip_statement(&mut self) {
        let mut depth = 0_usize;
        while let Some(tok) = self.peek() {
            if tok.kind == TokKind::Punct {
                match tok.text {
                    ";" if depth == 0 => {
                        self.pos = self.pos.saturating_add(1);
                        return;
                    }
                    "{" | "[" | "(" => depth = depth.saturating_add(1),
                    "}" if depth == 0 => return,
                    "}" | "]" | ")" => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 && tok.text == "}" {
                            self.pos = self.pos.saturating_add(1);
                            let _: bool = self.eat(";");
                            return;
                        }
                    }
                    _ => {}
                }
            }
            self.pos = self.pos.saturating_add(1);
        }
    }

    /// Skips a balanced `{ ... }` block whose `{` is the current token.
    fn skip_block(&mut self) {
        if !self.at("{") {
            return;
        }
        let mut depth = 0_usize;
        while let Some(tok) = self.bump() {
            if tok.kind != TokKind::Punct {
                continue;
            }
            if tok.text == "{" {
                depth = depth.saturating_add(1);
            } else if tok.text == "}" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return;
                }
            } else {
                // Other punctuation inside the block is irrelevant.
            }
        }
    }

    /// Parses file-level statements.
    fn parse_top_level(&mut self) {
        while let Some(tok) = self.peek() {
            match tok.text {
                "package" => {
                    self.pos = self.pos.saturating_add(1);
                    if let Some(name) = self.ident() {
                        self.hir.package = Some(name.text.trim_start_matches('.').to_owned());
                    }
                    self.skip_statement();
                }
                "import" => self.parse_import(tok),
                "option" => self.parse_option(),
                "message" | "enum" | "service" | "extend" => {
                    if !self.parse_declaration(&[]) {
                        self.skip_statement();
                    }
                }
                "}" => {
                    // Stray closing brace: skip it so parsing makes progress.
                    self.pos = self.pos.saturating_add(1);
                }
                _ => self.skip_statement(),
            }
        }
    }

    /// Parses a file-level `option name = value;`, recording simple (unparenthesized) names.
    fn parse_option(&mut self) {
        self.pos = self.pos.saturating_add(1);
        let key = self.peek().filter(|tok| tok.kind == TokKind::Ident);
        let val = self.peek_at(2).filter(|tok| tok.kind != TokKind::Punct);
        if let (Some(name), Some(value)) = (key, val)
            && self.peek_at(1).is_some_and(|tok| tok.text == "=")
            && self.peek_at(3).is_some_and(|tok| tok.text == ";")
        {
            drop(
                self.options
                    .insert(name.text.to_owned(), value.text.to_owned()),
            );
        }
        self.skip_statement();
    }

    /// Parses `import [public|weak] "path";`.
    fn parse_import(&mut self, first: Token<'_>) {
        self.pos = self.pos.saturating_add(1);
        let _: bool = self.eat("public") || self.eat("weak");
        if let Some(path) = self.peek().filter(|tok| tok.kind == TokKind::Str) {
            self.pos = self.pos.saturating_add(1);
            let _: bool = self.eat(";");
            let span = self.span_from(first);
            self.hir
                .imports
                .push(Import::new(path.text.to_owned(), None, None, false, span));
        } else {
            self.skip_statement();
        }
    }

    /// Parses `message`, `enum`, `service` or `extend` at the cursor inside `scope`.
    /// Returns `false` when the tokens do not form a declaration.
    fn parse_declaration(&mut self, scope: &[String]) -> bool {
        let Some(keyword) = self.peek() else {
            return false;
        };
        let is_block = self
            .peek_at(1)
            .is_some_and(|tok| tok.kind == TokKind::Ident)
            && self.peek_at(2).is_some_and(|tok| tok.text == "{");
        if !is_block {
            return false;
        }
        self.pos = self.pos.saturating_add(1);
        let Some(name) = self.ident() else {
            return false;
        };
        match keyword.text {
            "message" => self.parse_message(keyword, name.text, scope),
            "enum" => self.parse_enum(keyword, name.text, scope),
            "service" => self.parse_service(keyword, name.text),
            // Extensions add fields to a type declared elsewhere: nothing to attach here.
            _ => self.skip_block(),
        }
        true
    }

    /// Registers a message or enum named `name` inside `scope`; returns its path and index.
    fn declare(
        &mut self,
        name: &str,
        scope: &[String],
        kind: TypeKind,
        span: Span,
    ) -> (Vec<String>, usize) {
        let mut path = scope.to_vec();
        path.push(name.to_owned());
        let dotted = path.join(".");
        let _: bool = self.decls.insert(dotted.clone());
        let idx = self.hir.types.len();
        self.hir.types.push(TypeDecl::new(
            dotted,
            kind,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            span,
        ));
        (path, idx)
    }

    /// Updates the span of type `idx` to end at the token before the cursor.
    fn finish_span(&mut self, idx: usize, first: Token<'_>) {
        let span = self.span_from(first);
        if let Some(decl) = self.hir.types.get_mut(idx) {
            decl.span = span;
        }
    }

    /// Parses a message body (the cursor is on `{`).
    fn parse_message(&mut self, first: Token<'_>, name: &str, scope: &[String]) {
        let (path, idx) = self.declare(name, scope, TypeKind::Struct, self.span_from(first));
        let _: bool = self.eat("{");
        self.parse_message_body(idx, &path, false);
        self.finish_span(idx, first);
    }

    /// Parses message-body statements until the closing `}` (consumed).
    fn parse_message_body(&mut self, idx: usize, path: &[String], in_oneof: bool) {
        while let Some(tok) = self.peek() {
            match tok.text {
                "}" => {
                    self.pos = self.pos.saturating_add(1);
                    return;
                }
                ";" => self.pos = self.pos.saturating_add(1),
                "message" | "enum" | "extend" if self.parse_declaration(path) => {}
                "oneof"
                    if self
                        .peek_at(1)
                        .is_some_and(|next| next.kind == TokKind::Ident)
                        && self.peek_at(2).is_some_and(|next| next.text == "{") =>
                {
                    self.pos = self.pos.saturating_add(3);
                    // A oneof's fields belong to the enclosing message.
                    self.parse_message_body(idx, path, true);
                }
                "option" | "reserved" | "extensions" => self.skip_statement(),
                _ => self.parse_field(idx, path, in_oneof),
            }
        }
    }

    /// Parses one field, map field or group into message `idx`.
    fn parse_field(&mut self, idx: usize, path: &[String], in_oneof: bool) {
        let first = self.peek();
        let start = self.pos;
        let _: bool = self.eat("repeated") || self.eat("optional") || self.eat("required");
        if self.at("map") && self.peek_at(1).is_some_and(|tok| tok.text == "<") {
            self.parse_map_field(idx, path, first);
            return;
        }
        if self.at("group")
            && self
                .peek_at(1)
                .is_some_and(|tok| tok.kind == TokKind::Ident)
            && self.peek_at(2).is_some_and(|tok| tok.text == "=")
        {
            self.parse_group(idx, path, first, in_oneof);
            return;
        }
        let (Some(ty), Some(name)) = (self.ident(), self.ident()) else {
            self.pos = start;
            self.skip_statement();
            return;
        };
        if !self.at("=") {
            self.pos = start;
            self.skip_statement();
            return;
        }
        self.skip_statement();
        let span = first.map_or(EMPTY_SPAN, |tok| self.span_from(tok));
        if in_oneof {
            self.oneofs.push((path.join("."), name.text.to_owned()));
        }
        self.push_field(idx, path, name.text, ty.text, None, span);
    }

    /// Parses `map<K, V> name = N;`.
    fn parse_map_field(&mut self, idx: usize, path: &[String], first: Option<Token<'_>>) {
        self.pos = self.pos.saturating_add(2);
        let key = self.ident();
        let _: bool = self.eat(",");
        let value = self.ident();
        let _: bool = self.eat(">");
        let name = self.ident();
        self.skip_statement();
        if let (Some(key_ty), Some(value_ty), Some(field_name)) = (key, value, name) {
            let span = first.map_or(EMPTY_SPAN, |tok| self.span_from(tok));
            self.push_field(
                idx,
                path,
                field_name.text,
                value_ty.text,
                Some(key_ty.text),
                span,
            );
        }
    }

    /// Parses `[label] group Name = N { ... }`: a nested message plus a field of its type.
    fn parse_group(
        &mut self,
        idx: usize,
        path: &[String],
        first: Option<Token<'_>>,
        in_oneof: bool,
    ) {
        let _: bool = self.eat("group");
        let Some(name) = self.ident() else {
            return;
        };
        while let Some(tok) = self.peek() {
            if tok.text == "{" || tok.text == ";" || tok.text == "}" {
                break;
            }
            if tok.text == "[" {
                self.skip_statement_brackets();
            } else {
                self.pos = self.pos.saturating_add(1);
            }
        }
        if !self.eat("{") {
            self.skip_statement();
            return;
        }
        let span = first.map_or(EMPTY_SPAN, |tok| self.span_from(tok));
        let (group_path, group_idx) = self.declare(name.text, path, TypeKind::Struct, span);
        self.parse_message_body(group_idx, &group_path, false);
        if let Some(tok) = first {
            self.finish_span(group_idx, tok);
        }
        let field_name = name.text.to_ascii_lowercase();
        if in_oneof {
            self.oneofs.push((path.join("."), field_name.clone()));
        }
        self.push_field(idx, path, &field_name, name.text, None, span);
    }

    /// Skips a balanced `[ ... ]` option list at the cursor.
    fn skip_statement_brackets(&mut self) {
        let mut depth = 0_usize;
        while let Some(tok) = self.bump() {
            if tok.text == "[" {
                depth = depth.saturating_add(1);
            } else if tok.text == "]" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return;
                }
            } else {
                // Option contents are irrelevant.
            }
        }
    }

    /// Adds a field to message `idx` and queues its type reference for resolution.
    fn push_field(
        &mut self,
        idx: usize,
        path: &[String],
        name: &str,
        ty: &'src str,
        map_key: Option<&'src str>,
        span: Span,
    ) {
        let Some(decl) = self.hir.types.get_mut(idx) else {
            return;
        };
        if is_scalar(ty) {
            let type_name = map_key.map_or_else(|| ty.to_owned(), |key| format!("map[{key}]{ty}"));
            decl.fields
                .push(Field::new(Some(name.to_owned()), type_name, span));
            return;
        }
        let field_idx = decl.fields.len();
        decl.fields
            .push(Field::new(Some(name.to_owned()), String::new(), span));
        let key_idx = map_key.map(|key| {
            self.map_keys.push(key);
            self.map_keys.len().saturating_sub(1)
        });
        self.pending.push(PendingRef {
            raw: ty,
            scope: path.to_vec(),
            slot: RefSlot::Field {
                type_idx: idx,
                field_idx,
                map_key: key_idx,
            },
        });
    }

    /// Parses an enum body, recording its enumerator names for generated-code modeling.
    fn parse_enum(&mut self, first: Token<'_>, name: &str, scope: &[String]) {
        let (path, idx) = self.declare(name, scope, TypeKind::Enum, self.span_from(first));
        if self.eat("{") {
            let mut values = Vec::new();
            while let Some(tok) = self.peek() {
                if tok.text == "}" {
                    self.pos = self.pos.saturating_add(1);
                    break;
                }
                if tok.text == ";" {
                    self.pos = self.pos.saturating_add(1);
                    continue;
                }
                if tok.kind == TokKind::Ident
                    && self.peek_at(1).is_some_and(|next| next.text == "=")
                {
                    values.push(tok.text.to_owned());
                }
                self.skip_statement();
            }
            if !values.is_empty() {
                self.enum_values.push((path.join("."), values));
            }
        } else {
            self.skip_block();
        }
        self.finish_span(idx, first);
    }

    /// Parses a service body: each `rpc` becomes a method plus request/response fields.
    fn parse_service(&mut self, first: Token<'_>, name: &str) {
        let idx = self.hir.types.len();
        self.hir.types.push(TypeDecl::new(
            name.to_owned(),
            TypeKind::Interface,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            self.span_from(first),
        ));
        let _: bool = self.eat("{");
        while let Some(tok) = self.peek() {
            match tok.text {
                "}" => {
                    self.pos = self.pos.saturating_add(1);
                    break;
                }
                ";" => self.pos = self.pos.saturating_add(1),
                "rpc" => self.parse_rpc(idx, name, tok),
                _ => self.skip_statement(),
            }
        }
        self.finish_span(idx, first);
    }

    /// Parses one `( [stream] Type )` group of an rpc signature: the type and whether it is
    /// streamed.
    fn parse_rpc_type(&mut self) -> Option<(Token<'src>, bool)> {
        if !self.eat("(") {
            return None;
        }
        let streamed = self.at("stream")
            && self
                .peek_at(1)
                .is_some_and(|tok| tok.kind == TokKind::Ident);
        if streamed {
            self.pos = self.pos.saturating_add(1);
        }
        let ty = self.ident();
        if !self.eat(")") {
            return None;
        }
        ty.map(|tok| (tok, streamed))
    }

    /// Parses `rpc Name (Req) returns (Resp) (; | { options })`.
    fn parse_rpc(&mut self, svc_idx: usize, service: &str, first: Token<'_>) {
        self.pos = self.pos.saturating_add(1);
        let name = self.ident();
        let request = self.parse_rpc_type();
        let returns = self.eat("returns");
        let response = self.parse_rpc_type();
        if self.at("{") {
            self.skip_block();
            let _: bool = self.eat(";");
        } else {
            self.skip_statement();
        }
        let (Some(rpc), Some((req, client_streaming)), true, Some((resp, server_streaming))) =
            (name, request, returns, response)
        else {
            return;
        };
        let span = self.span_from(first);
        self.rpcs.push(generated::Rpc {
            service: service.to_owned(),
            name: rpc.text.to_owned(),
            request: req.text.trim_start_matches('.').to_owned(),
            response: resp.text.trim_start_matches('.').to_owned(),
            client_streaming,
            server_streaming,
        });
        if let Some(svc) = self.hir.types.get_mut(svc_idx) {
            svc.methods.push(rpc.text.to_owned());
        }
        for (role, ty) in [("request", req.text), ("response", resp.text)] {
            if is_scalar(ty) {
                continue;
            }
            self.push_field(
                svc_idx,
                &[],
                &format!("{}.{role}", rpc.text),
                ty,
                None,
                span,
            );
        }
        self.hir.callables.push(Callable::new(
            rpc.text.to_owned(),
            CallableKind::Method,
            Some(service.to_owned()),
            Vec::new(),
            vec![Param::new(
                Some("request".to_owned()),
                req.text.trim_start_matches('.').to_owned(),
            )],
            vec![resp.text.trim_start_matches('.').to_owned()],
            span,
        ));
    }

    /// Rewrites every queued reference to the name the type graph should match.
    fn resolve_pending(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        let pending = mem::take(&mut self.pending);
        let package = self.hir.package.as_deref();
        let pkg_segments: Vec<&str> = package.map_or_else(Vec::new, |pkg| {
            pkg.split('.').filter(|seg| !seg.is_empty()).collect()
        });
        let mut buf = String::new();
        for item in pending {
            let resolved = resolve_type(
                item.raw,
                &item.scope,
                &self.decls,
                package,
                &pkg_segments,
                &mut buf,
            );
            let RefSlot::Field {
                type_idx,
                field_idx,
                map_key,
            } = item.slot;
            let type_name = match map_key.and_then(|key| self.map_keys.get(key)) {
                Some(key) => format!("map[{key}]{resolved}"),
                None => resolved,
            };
            if let Some(field) = self
                .hir
                .types
                .get_mut(type_idx)
                .and_then(|decl| decl.fields.get_mut(field_idx))
            {
                field.type_name = type_name;
            }
        }
    }
}

/// Strips `package.` from `full` when a package is set, returning the file-local dotted name.
fn in_package<'name>(full: &'name str, package: Option<&str>) -> Option<&'name str> {
    let Some(pkg) = package else {
        return Some(full);
    };
    let rest = full.strip_prefix(pkg)?;
    rest.strip_prefix('.')
}

/// Resolves a type reference written inside `scope` to the name the core should match.
///
/// - Scalars stay as written.
/// - A reference that names a declaration of this file under protobuf's scoping rules (the
///   innermost enclosing scope outward, through the file's package; a leading `.` is
///   absolute) resolves to that declaration's dotted path in the file (`Outer.Inner`). The
///   core matches proto type names exactly (nested types never match by their last segment),
///   and this file's own declarations first.
/// - Well-known types (`google.protobuf.*`) are external and resolve to `""`.
/// - Any other reference names a declaration of another file. It keeps every qualifier it
///   was written with (`b.Configuration`, `other.pkg.Remote.Nested`), so the core only binds
///   it to a declaration whose dotted name and package carry them: never to a same-named
///   type of this file or of an unrelated package.
fn resolve_type(
    raw: &str,
    scope: &[String],
    decls: &BTreeSet<String>,
    package: Option<&str>,
    pkg_segments: &[&str],
    buf: &mut String,
) -> String {
    if is_scalar(raw) {
        return raw.to_owned();
    }
    let absolute = raw.starts_with('.');
    let name = raw.trim_start_matches('.');
    // Every scope the reference may be relative to, innermost first: the enclosing messages,
    // then the package and each of its parents, then the root.
    if !absolute {
        let total_depth = pkg_segments.len().saturating_add(scope.len());
        for depth in (1..=total_depth).rev() {
            buf.clear();
            let mut first = true;
            for seg in pkg_segments
                .iter()
                .copied()
                .chain(scope.iter().map(String::as_str))
                .take(depth)
            {
                if !first {
                    buf.push('.');
                }
                buf.push_str(seg);
                first = false;
            }
            buf.push('.');
            buf.push_str(name);
            if let Some(local) = in_package(buf, package)
                && decls.contains(local)
            {
                return local.to_owned();
            }
        }
    }
    if let Some(local) = in_package(name, package)
        && decls.contains(local)
    {
        return local.to_owned();
    }
    if WELL_KNOWN_PACKAGES
        .iter()
        .any(|prefix| name.starts_with(prefix))
    {
        return String::new();
    }
    if shadowed_by_own_declaration(name, decls, package) {
        return String::new();
    }
    name.to_owned()
}

/// Whether the core, which checks a qualifier only against a declaration's package segments,
/// would bind `name` (a declaration of another file) to one of this file's own declarations:
/// a suffix of it is declared here and the qualifier before that suffix is empty (`.Outer`
/// from package `p`) or a segment of this file's package (`.b.Foo` from package `a.b`).
fn shadowed_by_own_declaration(
    name: &str,
    decls: &BTreeSet<String>,
    package: Option<&str>,
) -> bool {
    let mut tail_start = 0_usize;
    let mut prev_qual: Option<&str> = None;
    loop {
        let tail = name.get(tail_start..).unwrap_or("");
        if decls.contains(tail)
            && prev_qual
                .is_none_or(|qual| package.is_some_and(|pkg| pkg.split('.').any(|seg| seg == qual)))
        {
            return true;
        }
        let Some(dot) = tail.find('.') else {
            return false;
        };
        prev_qual = tail.get(..dot);
        tail_start = tail_start.saturating_add(dot).saturating_add(1);
    }
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{CallableKind, File, TypeKind};

    use super::file;

    #[test]
    fn extracts_proto_package_imports_messages_enums_and_services() {
        let source = concat!(
            "syntax = \"proto3\";\n",
            "package acme.v1;\n",
            "import \"google/protobuf/empty.proto\";\n",
            "\n",
            "enum Status { STATUS_UNSPECIFIED = 0; }\n",
            "\n",
            "message GetRequest {\n",
            "  string id = 1;\n",
            "  repeated Item items = 2;\n",
            "}\n",
            "\n",
            "service StoreService {\n",
            "  rpc Get(GetRequest) returns (GetResponse);\n",
            "}\n",
        );

        let hir = file(source);

        assert_eq!(hir.package.as_deref(), Some("acme.v1"));
        assert_eq!(hir.imports.len(), 1);
        assert_eq!(hir.imports[0].path, "google/protobuf/empty.proto");

        assert_eq!(hir.types.len(), 3);
        assert_eq!(hir.types[0].kind, TypeKind::Enum);
        assert_eq!(hir.types[1].kind, TypeKind::Struct);
        assert_eq!(hir.types[1].fields.len(), 2);
        assert_eq!(hir.types[1].fields[1].type_name, "Item");
        assert_eq!(hir.types[2].kind, TypeKind::Interface);
        assert_eq!(hir.types[2].methods, ["Get"]);

        assert_eq!(hir.callables.len(), 1);
        assert_eq!(hir.callables[0].kind, CallableKind::Method);
        assert_eq!(hir.callables[0].owner_type.as_deref(), Some("StoreService"));
        assert_eq!(hir.callables[0].params[0].type_name, "GetRequest");
        assert_eq!(hir.callables[0].return_types, ["GetResponse"]);
    }

    #[test]
    fn handles_nested_maps_oneofs_options_and_qualified_references() {
        let source = concat!(
            "syntax = \"proto3\";\n",
            "package acme.v1;\n",
            "/* block\n comment */\n",
            "option go_package = \"x\";\n",
            "message Outer {\n",
            "  message Inner { Leaf leaf = 1; }\n",
            "  enum Kind { KIND_A = 0; }\n",
            "  Inner inner = 1;\n",
            "  map<string, Leaf> by_name = 2;\n",
            "  oneof choice {\n",
            "    .acme.v1.Leaf leaf = 3 [deprecated = true];\n",
            "    google.protobuf.Duration timeout = 4;\n",
            "  }\n",
            "  other.pkg.Remote remote = 5;\n",
            "  other.pkg.Remote.Nested nested = 6;\n",
            "  Kind kind = 7;\n",
            "}\n",
            "message Leaf {\n",
            "  string id = 1;\n",
            "}\n",
            "service Svc {\n",
            "  rpc Call(stream Outer) returns (stream Leaf) {\n",
            "    option (google.api.http) = { post: \"/v1\" body: \"*\" };\n",
            "  }\n",
            "}\n",
        );
        let hir = file(source);

        let names: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
        assert_eq!(names, ["Outer", "Outer.Inner", "Outer.Kind", "Leaf", "Svc"]);

        let outer: Vec<(&str, &str)> = hir.types[0]
            .fields
            .iter()
            .map(|field| {
                (
                    field.name.as_deref().unwrap_or(""),
                    field.type_name.as_str(),
                )
            })
            .collect();
        assert_eq!(
            outer,
            [
                ("inner", "Outer.Inner"),
                ("by_name", "map[string]Leaf"),
                ("leaf", "Leaf"),
                ("timeout", ""),
                ("remote", "other.pkg.Remote"),
                ("nested", "other.pkg.Remote.Nested"),
                ("kind", "Outer.Kind"),
            ]
        );
        assert_eq!(hir.types[1].fields[0].type_name, "Leaf");

        let svc: Vec<(&str, &str)> = hir.types[4]
            .fields
            .iter()
            .map(|field| {
                (
                    field.name.as_deref().unwrap_or(""),
                    field.type_name.as_str(),
                )
            })
            .collect();
        assert_eq!(svc, [("Call.request", "Outer"), ("Call.response", "Leaf")]);
        assert_eq!(hir.callables[0].params[0].type_name, "Outer");
        assert_eq!(hir.callables[0].return_types, ["Leaf"]);
    }

    /// Field type names of `hir.types[idx]`, in declaration order.
    fn field_types(hir: &File, idx: usize) -> Vec<&str> {
        hir.types[idx]
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect()
    }

    #[test]
    fn qualified_reference_to_another_package_keeps_its_qualifier() {
        // `b.Configuration` inside package `a` is package `b`'s type, never the same-file
        // `a.Configuration` (repro/fq).
        let hir = file(concat!(
            "syntax = \"proto3\";\n",
            "package a;\n",
            "import \"b.proto\";\n",
            "message Configuration { int32 x = 1; }\n",
            "message Holder {\n",
            "  b.Configuration conf = 1;\n",
            "  .b.Configuration abs = 2;\n",
            "  a.Configuration own = 3;\n",
            "  .a.Configuration own_abs = 4;\n",
            "  Configuration short = 5;\n",
            "  y.Status status = 6;\n",
            "}\n",
        ));
        assert_eq!(
            field_types(&hir, 1),
            [
                "b.Configuration",
                "b.Configuration",
                "Configuration",
                "Configuration",
                "Configuration",
                "y.Status",
            ]
        );
    }

    #[test]
    fn nested_references_resolve_to_the_dotted_declaration_path() {
        // Protobuf scoping: innermost enclosing message outward, then the package and its
        // parents (repro/nested).
        let hir = file(concat!(
            "syntax = \"proto3\";\n",
            "package p.q;\n",
            "message Outer {\n",
            "  message Inner {\n",
            "    Outer up = 1;\n",
            "    Kind kind = 2;\n",
            "    Inner self_ref = 3;\n",
            "  }\n",
            "  enum Kind { K = 0; }\n",
            "  Inner inner = 1;\n",
            "}\n",
            "message Other {\n",
            "  Outer.Inner a = 1;\n",
            "  q.Outer.Inner b = 2;\n",
            "  .p.q.Outer.Kind c = 3;\n",
            "  map<string, Outer.Inner> d = 4;\n",
            "  Inner e = 5;\n",
            "  .Outer f = 6;\n",
            "}\n",
        ));
        let names: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
        assert_eq!(names, ["Outer", "Outer.Inner", "Outer.Kind", "Other"]);
        assert_eq!(field_types(&hir, 1), ["Outer", "Outer.Kind", "Outer.Inner"]);
        assert_eq!(field_types(&hir, 0), ["Outer.Inner"]);
        // `Inner` outside `Outer` is not in scope: another file's. `.Outer` is the root
        // package's, which the core cannot tell from this file's `p.q.Outer`: dropped.
        assert_eq!(
            field_types(&hir, 3),
            [
                "Outer.Inner",
                "Outer.Inner",
                "Outer.Kind",
                "map[string]Outer.Inner",
                "Inner",
                "",
            ]
        );
    }

    #[test]
    fn resolves_types_and_oneof_enums_without_package_statement() {
        let hir = file(concat!(
            "syntax = \"proto3\";\n",
            "option go_package = \"kvtest\";\n",
            "enum Mode { MODE_UNSPECIFIED = 0; MODE_FAST = 1; }\n",
            "message Outer {\n",
            "  message Inner { Mode mode = 1; }\n",
            "  oneof choice {\n",
            "    Inner inner = 1;\n",
            "    other.Remote remote = 2;\n",
            "  }\n",
            "}\n",
        ));
        assert_eq!(hir.package, None);
        assert_eq!(field_types(&hir, 1), ["Outer.Inner", "other.Remote"]);
        assert_eq!(field_types(&hir, 2), ["Mode"]);
        assert!(
            hir.generated
                .iter()
                .any(|entry| entry.language == "go" && entry.name == "Outer_Inner")
        );
        assert!(
            hir.generated
                .iter()
                .any(|entry| entry.language == "go" && entry.name == "Mode_MODE_FAST")
        );
    }
}
