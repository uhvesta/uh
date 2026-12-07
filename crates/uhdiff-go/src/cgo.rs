//! Extracts cgo C preamble function definitions, their calls, and `//export` bindings.

use core::iter;

use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Param, Visibility,
};
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{AstNode, fields, for_each_named_child, kinds};

/// Prefix of hidden file-level bindings marking functions defined in a file's cgo preamble.
const CGO_BINDING_PREFIX: &str = "{cgo}";
/// Prefix of hidden package-level bindings marking Go functions exported via `//export`.
const EXPORT_BINDING_PREFIX: &str = "{export}";

/// Extracts cgo preamble C definitions and `//export` Go-callable bindings when the file
/// imports `"C"`.
pub(crate) fn extract(root: AstNode<'_>, source: &str, file_span: Span, hir: &mut hir::File) {
    if !hir.imports.iter().any(|import| import.path == "C") {
        return;
    }
    let ks = kinds();
    let fs = fields();
    let mut children: Vec<AstNode<'_>> = Vec::new();
    for_each_named_child(root, |child| children.push(child));

    let lines = LineIndex::new(source);
    for (idx, &child) in children.iter().enumerate() {
        if child.kind_id() == ks.import_declaration && imports_c(child, source) {
            let preamble = collect_preamble(&children, idx, source);
            if !preamble.text.is_empty() {
                extract_preamble_defs(&preamble, &lines, file_span, hir);
            }
        } else if child.kind_id() == ks.function_declaration
            && let Some(name_node) = child.child_by_field_id(fs.name)
        {
            let go_name = name_node.text(source);
            let fn_span = child.span();
            for export_name in collect_exports(&children, idx, source) {
                hir.bindings.push(Binding::new(
                    format!("{EXPORT_BINDING_PREFIX}{export_name}"),
                    BindingSource::FunctionValue {
                        target: go_name.to_owned(),
                    },
                    None,
                    file_span,
                    fn_span,
                ));
            }
        } else {
            // Other top-level declaration.
        }
    }
}

/// Returns `true` when `import_decl` contains an `import_spec` for `"C"`.
fn imports_c(import_decl: AstNode<'_>, source: &str) -> bool {
    let ks = kinds();
    let fs = fields();
    let mut found = false;
    for_each_named_child(import_decl, |child| {
        if child.kind_id() == ks.import_spec {
            found |= is_c_spec(child, source, fs.path);
        } else if child.kind_id() == ks.import_spec_list {
            for_each_named_child(child, |spec| {
                if spec.kind_id() == ks.import_spec {
                    found |= is_c_spec(spec, source, fs.path);
                }
            });
        } else {
            // Comment or punctuation.
        }
    });
    found
}

/// Returns `true` when `spec`'s path literal is `"C"`.
fn is_c_spec(spec: AstNode<'_>, source: &str, path_field: u16) -> bool {
    spec.child_by_field_id(path_field)
        .is_some_and(|path| path.text(source).trim_matches(|ch| ch == '"' || ch == '`') == "C")
}

/// Stripped C preamble text together with source byte offset per byte of `text`.
#[derive(Debug)]
struct Preamble {
    /// Stripped C text.
    text: String,
    /// Go source byte offset corresponding to each byte in `text`.
    offsets: Vec<usize>,
}

/// Collects contiguous top-level comments immediately preceding `children[import_idx]`.
fn collect_preamble(children: &[AstNode<'_>], import_idx: usize, source: &str) -> Preamble {
    let ks = kinds();
    let Some(import_node) = children.get(import_idx) else {
        return Preamble {
            text: String::new(),
            offsets: Vec::new(),
        };
    };
    let mut next_start_line = import_node.span().start_line;
    let mut comments: Vec<AstNode<'_>> = Vec::new();
    for &prev in children.get(..import_idx).unwrap_or_default().iter().rev() {
        if prev.kind_id() != ks.comment {
            break;
        }
        let span = prev.span();
        if span.end_line.saturating_add(1) < next_start_line {
            break;
        }
        next_start_line = span.start_line;
        comments.push(prev);
    }
    comments.reverse();

    let mut text = String::new();
    let mut offsets = Vec::new();
    for comment in comments {
        let start = comment.start_byte();
        let end = comment.end_byte();
        let Some(raw) = source.get(start..end) else {
            continue;
        };
        let (inner, inner_start) = raw.strip_prefix("//").map_or_else(
            || {
                raw.strip_prefix("/*")
                    .and_then(|block| block.strip_suffix("*/"))
                    .map_or((raw, start), |rest| (rest, start.saturating_add(2)))
            },
            |rest| (rest, start.saturating_add(2)),
        );
        text.push_str(inner);
        offsets.extend(inner_start..inner_start.saturating_add(inner.len()));
        text.push('\n');
        offsets.push(end);
    }
    Preamble { text, offsets }
}

/// Collects `//export <Name>` directives from contiguous comments immediately preceding
/// `children[fn_idx]`.
fn collect_exports(children: &[AstNode<'_>], fn_idx: usize, source: &str) -> Vec<String> {
    let ks = kinds();
    let Some(fn_node) = children.get(fn_idx) else {
        return Vec::new();
    };
    let mut next_start_line = fn_node.span().start_line;
    let mut comments: Vec<AstNode<'_>> = Vec::new();
    for &prev in children.get(..fn_idx).unwrap_or_default().iter().rev() {
        if prev.kind_id() != ks.comment {
            break;
        }
        let span = prev.span();
        if span.end_line.saturating_add(1) < next_start_line {
            break;
        }
        next_start_line = span.start_line;
        comments.push(prev);
    }
    comments.reverse();
    let mut names = Vec::new();
    for comment in comments {
        for line in comment.text(source).lines() {
            if let Some(rest) = line.trim_start().strip_prefix("//export")
                && rest.starts_with(|ch: char| ch.is_ascii_whitespace())
            {
                let name = rest.trim();
                if is_c_ident(name) {
                    names.push(name.to_owned());
                }
            }
        }
    }
    names
}

/// Fast 1-based line lookup for byte offsets in Go source.
#[derive(Debug)]
struct LineIndex {
    /// Byte offsets where each line starts (`line_starts[0] == 0` for line 1).
    line_starts: Vec<usize>,
    /// Total source length in bytes.
    len: usize,
}

impl LineIndex {
    /// Builds a line-start offset index over `source`.
    fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        for (idx, byte) in source.as_bytes().iter().enumerate() {
            if *byte == b'\n' {
                line_starts.push(idx.saturating_add(1));
            }
        }
        Self {
            line_starts,
            len: source.len(),
        }
    }

    /// Returns the 1-based line number containing `byte_offset`.
    fn line_of(&self, byte_offset: usize) -> u32 {
        let clamped = byte_offset.min(self.len);
        let idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        u32::try_from(idx.saturating_add(1)).unwrap_or(u32::MAX)
    }

    /// Maps a byte range `[c_start .. c_end]` inside `preamble` back to a Go [`Span`].
    fn span(&self, preamble: &Preamble, c_start: usize, c_end: usize) -> Span {
        let start_byte = preamble
            .offsets
            .get(c_start)
            .copied()
            .unwrap_or_else(|| preamble.offsets.last().copied().unwrap_or(0));
        let end_byte = if c_end > c_start {
            preamble
                .offsets
                .get(c_end.saturating_sub(1))
                .map_or(start_byte, |&offset| offset.saturating_add(1))
        } else {
            start_byte
        };
        let start_line = self.line_of(start_byte);
        let end_line = self.line_of(end_byte.saturating_sub(1).max(start_byte));
        Span::new(
            start_line,
            end_line,
            u32::try_from(start_byte).unwrap_or(u32::MAX),
            u32::try_from(end_byte).unwrap_or(u32::MAX),
        )
    }
}

/// Kind of token produced by the lightweight C lexer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokenKind {
    /// Identifier or keyword.
    Ident,
    /// `{`.
    LBrace,
    /// `}`.
    RBrace,
    /// `(`.
    LParen,
    /// `)`.
    RParen,
    /// `;`.
    Semi,
    /// `,`.
    Comma,
    /// `.` or `->` member access operator.
    MemberOp,
    /// `=`.
    Assign,
    /// String or char literal, or any other punctuation/number.
    Other,
}

/// One C token with its byte range in [`Preamble::text`].
#[derive(Debug, Clone, Copy)]
struct Token {
    /// Token kind.
    kind: TokenKind,
    /// Start byte offset in `Preamble::text`.
    start: usize,
    /// End byte offset in `Preamble::text`.
    end: usize,
}

impl Token {
    /// Returns this token's slice in `text`.
    fn text<'src>(&self, text: &'src str) -> &'src str {
        text.get(self.start..self.end).unwrap_or_default()
    }
}

/// Tokenizes C preamble text, skipping comments, preprocessor directives, and string/char
/// contents.
fn tokenize_c(text: &str) -> Vec<Token> {
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let mut at = 0_usize;
    let mut line_start = true;
    while let Some(&byte) = bytes.get(at) {
        if byte == b'\n' {
            line_start = true;
            at = at.saturating_add(1);
            continue;
        }
        if byte.is_ascii_whitespace() {
            at = at.saturating_add(1);
            continue;
        }
        // Preprocessor directive at start of line (`#include ...`, `#define ... \`).
        if line_start && byte == b'#' {
            at = skip_preprocessor_line(bytes, at);
            line_start = true;
            continue;
        }
        line_start = false;
        if byte == b'/' && bytes.get(at.saturating_add(1)) == Some(&b'/') {
            while bytes.get(at).is_some_and(|&ch| ch != b'\n') {
                at = at.saturating_add(1);
            }
            continue;
        }
        if byte == b'/' && bytes.get(at.saturating_add(1)) == Some(&b'*') {
            at = at.saturating_add(2);
            while at < bytes.len() {
                if bytes.get(at) == Some(&b'*') && bytes.get(at.saturating_add(1)) == Some(&b'/') {
                    at = at.saturating_add(2);
                    break;
                }
                at = at.saturating_add(1);
            }
            continue;
        }
        if byte == b'"' || byte == b'\'' {
            let start = at;
            at = skip_quoted(bytes, at, byte);
            tokens.push(Token {
                kind: TokenKind::Other,
                start,
                end: at,
            });
            continue;
        }
        if byte == b'-' && bytes.get(at.saturating_add(1)) == Some(&b'>') {
            tokens.push(Token {
                kind: TokenKind::MemberOp,
                start: at,
                end: at.saturating_add(2),
            });
            at = at.saturating_add(2);
            continue;
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            let start = at;
            at = at.saturating_add(1);
            while bytes
                .get(at)
                .is_some_and(|&ch| ch.is_ascii_alphanumeric() || ch == b'_')
            {
                at = at.saturating_add(1);
            }
            tokens.push(Token {
                kind: TokenKind::Ident,
                start,
                end: at,
            });
            continue;
        }
        let kind = match byte {
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b';' => TokenKind::Semi,
            b',' => TokenKind::Comma,
            b'.' => TokenKind::MemberOp,
            b'=' => TokenKind::Assign,
            _ => TokenKind::Other,
        };
        tokens.push(Token {
            kind,
            start: at,
            end: at.saturating_add(1),
        });
        at = at.saturating_add(1);
    }
    tokens
}

/// Skips a `#...` preprocessor directive, honoring trailing `\` line continuations.
fn skip_preprocessor_line(bytes: &[u8], mut at: usize) -> usize {
    while let Some(&byte) = bytes.get(at) {
        if byte == b'\n' {
            let escaped = at > 0 && bytes.get(at.saturating_sub(1)) == Some(&b'\\')
                || at > 1
                    && bytes.get(at.saturating_sub(1)) == Some(&b'\r')
                    && bytes.get(at.saturating_sub(2)) == Some(&b'\\');
            at = at.saturating_add(1);
            if !escaped {
                break;
            }
        } else {
            at = at.saturating_add(1);
        }
    }
    at
}

/// Skips a C string or char literal starting at `quote` (`"` or `'`).
fn skip_quoted(bytes: &[u8], mut at: usize, quote: u8) -> usize {
    at = at.saturating_add(1);
    while let Some(&byte) = bytes.get(at) {
        at = at.saturating_add(1);
        if byte == b'\\' && at < bytes.len() {
            at = at.saturating_add(1);
        } else if byte == quote {
            break;
        } else {
            // Literal character.
        }
    }
    at
}

/// Scans tokenized C preamble text for top-level function definitions and their calls.
fn extract_preamble_defs(
    preamble: &Preamble,
    lines: &LineIndex,
    file_span: Span,
    hir: &mut hir::File,
) {
    let tokens = tokenize_c(&preamble.text);
    let mut decl_start = 0_usize;
    let mut idx = 0_usize;
    while let Some(&tok) = tokens.get(idx) {
        if tok.kind == TokenKind::Semi {
            decl_start = idx.saturating_add(1);
            idx = decl_start;
            continue;
        }
        if tok.kind != TokenKind::LBrace {
            idx = idx.saturating_add(1);
            continue;
        }
        let body_close = matching_brace(&tokens, idx);
        let header = tokens.get(decl_start..idx).unwrap_or_default();
        if let Some((fn_name, param_tokens, header_start)) =
            parse_c_func_header(header, &preamble.text)
        {
            let body_end_offset = tokens
                .get(body_close)
                .map_or(preamble.text.len(), |end_tok| end_tok.end);
            let fn_span = lines.span(preamble, header_start, body_end_offset);
            let params = parse_c_params(param_tokens, &preamble.text);
            let cgo_idx = hir.callables.len();
            hir.callables.push(
                Callable::new(
                    fn_name.clone(),
                    CallableKind::Function,
                    None,
                    Vec::new(),
                    params,
                    Vec::new(),
                    fn_span,
                )
                .with_visibility(Visibility::Module),
            );
            hir.bindings.push(Binding::new(
                format!("{CGO_BINDING_PREFIX}{fn_name}"),
                BindingSource::FunctionValue { target: fn_name },
                None,
                file_span,
                fn_span,
            ));
            let body_tokens = tokens
                .get(idx.saturating_add(1)..body_close)
                .unwrap_or_default();
            emit_c_body_calls(body_tokens, preamble, lines, cgo_idx, hir);
        }
        decl_start = body_close.saturating_add(1);
        idx = decl_start;
    }
}

/// Finds the index of the `}` matching `{` at `open_idx`.
fn matching_brace(tokens: &[Token], open_idx: usize) -> usize {
    let mut depth = 0_usize;
    for (offset, tok) in tokens
        .get(open_idx..)
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        match tok.kind {
            TokenKind::LBrace => depth = depth.saturating_add(1),
            TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return open_idx.saturating_add(offset);
                }
            }
            TokenKind::Ident
            | TokenKind::LParen
            | TokenKind::RParen
            | TokenKind::Semi
            | TokenKind::Comma
            | TokenKind::MemberOp
            | TokenKind::Assign
            | TokenKind::Other => {}
        }
    }
    tokens.len().saturating_sub(1)
}

/// Checks whether `header` (the tokens at brace depth 0 before `{`) is a C function
/// definition header `<specifiers/return type> <name>(<params>)`.
fn parse_c_func_header<'tok>(
    header: &'tok [Token],
    text: &str,
) -> Option<(String, &'tok [Token], usize)> {
    let last_idx = header.len().checked_sub(1)?;
    if header.get(last_idx)?.kind != TokenKind::RParen {
        return None;
    }
    let mut depth = 0_usize;
    let mut open_idx = None;
    for idx in (0..=last_idx).rev() {
        match header.get(idx)?.kind {
            TokenKind::RParen => depth = depth.saturating_add(1),
            TokenKind::LParen => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    open_idx = Some(idx);
                    break;
                }
            }
            TokenKind::Ident
            | TokenKind::LBrace
            | TokenKind::RBrace
            | TokenKind::Semi
            | TokenKind::Comma
            | TokenKind::MemberOp
            | TokenKind::Assign
            | TokenKind::Other => {}
        }
    }
    let lparen = open_idx?;
    let name_idx = lparen.checked_sub(1)?;
    if name_idx == 0 {
        return None;
    }
    let name_tok = header.get(name_idx)?;
    if name_tok.kind != TokenKind::Ident {
        return None;
    }
    let fn_name = name_tok.text(text);
    if is_c_keyword(fn_name) {
        return None;
    }
    if header
        .get(..name_idx)
        .unwrap_or_default()
        .iter()
        .any(|tok| tok.kind == TokenKind::Assign)
    {
        return None;
    }
    let start_offset = header.first()?.start;
    let params = header
        .get(lparen.saturating_add(1)..last_idx)
        .unwrap_or_default();
    Some((fn_name.to_owned(), params, start_offset))
}

/// Builds placeholder [`Param`] entries from C function parameters (for arity checks).
fn parse_c_params(param_tokens: &[Token], text: &str) -> Vec<Param> {
    if param_tokens.is_empty()
        || (param_tokens.len() == 1
            && param_tokens
                .first()
                .is_some_and(|tok| tok.text(text) == "void"))
    {
        return Vec::new();
    }
    let mut count = 1_usize;
    let mut depth = 0_usize;
    for tok in param_tokens {
        match tok.kind {
            TokenKind::LParen => depth = depth.saturating_add(1),
            TokenKind::RParen => depth = depth.saturating_sub(1),
            TokenKind::Comma if depth == 0 => count = count.saturating_add(1),
            TokenKind::Ident
            | TokenKind::LBrace
            | TokenKind::RBrace
            | TokenKind::Semi
            | TokenKind::Comma
            | TokenKind::MemberOp
            | TokenKind::Assign
            | TokenKind::Other => {}
        }
    }
    iter::repeat_with(|| Param::new(None, String::new()))
        .take(count)
        .collect()
}

/// Scans C function body tokens for bare call expressions `callee(args)`.
fn emit_c_body_calls(
    body: &[Token],
    preamble: &Preamble,
    lines: &LineIndex,
    cgo_idx: usize,
    hir: &mut hir::File,
) {
    let mut idx = 0_usize;
    while let Some(&tok) = body.get(idx) {
        if tok.kind == TokenKind::Ident
            && let Some(next) = body.get(idx.saturating_add(1))
            && next.kind == TokenKind::LParen
        {
            let preceded_by_member = idx
                .checked_sub(1)
                .and_then(|prev| body.get(prev))
                .is_some_and(|prev| prev.kind == TokenKind::MemberOp);
            let callee = tok.text(&preamble.text);
            if !preceded_by_member && !is_c_keyword(callee) {
                let (close_idx, arg_count) = call_args_end_and_count(body, idx.saturating_add(1));
                let end_offset = body.get(close_idx).map_or(next.end, |end_tok| end_tok.end);
                let call_span = lines.span(preamble, tok.start, end_offset);
                let mut site = CallSite::new(
                    callee.to_owned(),
                    None,
                    Vec::new(),
                    Some(cgo_idx),
                    call_span,
                );
                if let Ok(count) = u32::try_from(arg_count) {
                    site = site.with_arg_count(count);
                }
                hir.calls.push(site);
            }
        }
        idx = idx.saturating_add(1);
    }
}

/// Finds the matching `)` for `(` at `lparen_idx` and counts top-level arguments.
fn call_args_end_and_count(tokens: &[Token], lparen_idx: usize) -> (usize, usize) {
    let mut depth = 0_usize;
    let mut has_arg = false;
    let mut commas = 0_usize;
    for (offset, tok) in tokens
        .get(lparen_idx..)
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        match tok.kind {
            TokenKind::LParen => {
                if depth >= 1 {
                    has_arg = true;
                }
                depth = depth.saturating_add(1);
            }
            TokenKind::RParen => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let count = if has_arg { commas.saturating_add(1) } else { 0 };
                    return (lparen_idx.saturating_add(offset), count);
                }
                has_arg = true;
            }
            TokenKind::Comma if depth == 1 => {
                commas = commas.saturating_add(1);
            }
            TokenKind::Ident
            | TokenKind::LBrace
            | TokenKind::RBrace
            | TokenKind::Semi
            | TokenKind::Comma
            | TokenKind::MemberOp
            | TokenKind::Assign
            | TokenKind::Other => {
                if depth >= 1 {
                    has_arg = true;
                }
            }
        }
    }
    (tokens.len().saturating_sub(1), 0)
}

/// Returns `true` for C keywords that precede `(` or cannot name a C function.
fn is_c_keyword(ident: &str) -> bool {
    matches!(
        ident,
        "if" | "else"
            | "for"
            | "while"
            | "do"
            | "switch"
            | "case"
            | "default"
            | "return"
            | "break"
            | "continue"
            | "goto"
            | "sizeof"
            | "typeof"
            | "alignof"
            | "_Alignof"
            | "_Generic"
            | "defined"
            | "struct"
            | "union"
            | "enum"
            | "typedef"
    )
}

/// Returns `true` if `text` is a valid C/Go identifier.
fn is_c_ident(text: &str) -> bool {
    text.chars()
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && text
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::BindingSource;

    use crate::extract::file;

    #[test]
    fn extracts_cgo_preamble_definitions_calls_and_exports() {
        let source = concat!(
            "package a\n",
            "\n",
            "/*\n",
            "#include <stdint.h>\n",
            "int proto_only(int x);\n",
            "static inline int add(int x, int y) {\n",
            "    if (x > 0) {\n",
            "        return helper(x) + y;\n",
            "    }\n",
            "    return 0;\n",
            "}\n",
            "*/\n",
            "import \"C\"\n",
            "\n",
            "func Use() {\n",
            "    C.add(1, 2)\n",
            "}\n",
            "\n",
            "//export GoCallback\n",
            "func GoCallback(x int) int {\n",
            "    return x\n",
            "}\n",
        );
        let hir = file(source).expect("valid cgo file should extract");
        let add_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "add")
            .expect("preamble C function add");
        assert_eq!(hir.callables[add_idx].params.len(), 2);
        let helper_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "helper")
            .expect("helper call inside preamble");
        assert_eq!(helper_call.enclosing_callable, Some(add_idx));
        assert_eq!(helper_call.arg_count, Some(1));
        assert!(
            hir.callables
                .iter()
                .all(|callable| callable.name != "proto_only")
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "{cgo}add"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "add".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "{export}GoCallback"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "GoCallback".to_owned(),
                    }
        }));
    }

    #[test]
    fn ignores_comment_separated_by_blank_line_before_import_c() {
        let source = concat!(
            "package a\n",
            "// static inline int not_preamble(int x) { return x; }\n",
            "\n",
            "import \"C\"\n",
        );
        let hir = file(source).expect("valid Go");
        assert!(hir.callables.is_empty(), "{:?}", hir.callables);
    }
}
