//! Byte-preserving neutralization of declaration-wrapping macros.
//!
//! Tree-sitter parses C/C++ without running the preprocessor, so project macros such as
//! `SAMPLE_INLINE`, `class SAMPLE_API logger`, `FMT_CONSTEXPR auto f()`, or
//! `SAMPLE_NAMESPACE_BEGIN` derail whole declarations. This pass rewrites those tokens
//! in place (padding with spaces) so every byte offset and line number stays identical
//! to the original source.

use alloc::borrow::Cow;

use crate::types::split_top_level;
use core::{mem, str};

/// Identifier suffixes of attribute-like macros that expand to specifiers or nothing
/// (export/visibility, `inline`, `constexpr`, `noexcept`, `[[nodiscard]]`, ...).
const ATTRIBUTE_SUFFIXES: &[&str] = &[
    "_API",
    "_EXPORT",
    "_IMPORT",
    "_INLINE",
    "_FUNC",
    "_CONSTEXPR",
    "_CONSTEXPR14",
    "_CONSTEXPR17",
    "_CONSTEXPR20",
    "_CONSTEVAL",
    "_NOEXCEPT",
    "_NODISCARD",
    "_NORETURN",
    "_DEPRECATED",
    "_MAYBE_UNUSED",
    "_UNUSED",
    "_FORCEINLINE",
    "_NOINLINE",
    "_VISIBILITY",
    "_MUST_USE_RESULT",
    "_BEGIN_EXPORT",
    "_END_EXPORT",
    "_LIFETIME_BOUND",
    "_NO_UNIQUE_ADDRESS",
    "_GUARDED_BY",
    "_PT_GUARDED_BY",
    "_LOCKS_EXCLUDED",
    "_EXCLUSIVE_LOCKS_REQUIRED",
    "_SHARED_LOCKS_REQUIRED",
    "_EXCLUSIVE_LOCK_FUNCTION",
    "_SHARED_LOCK_FUNCTION",
    "_UNLOCK_FUNCTION",
    "_ASSERT_EXCLUSIVE_LOCK",
    "_ASSERT_SHARED_LOCK",
    "_LOCKABLE",
    "_SCOPED_LOCKABLE",
    "_NO_THREAD_SAFETY_ANALYSIS",
    "_DIAGNOSTIC_PUSH",
    "_DIAGNOSTIC_POP",
    "_WARNING_PUSH",
    "_WARNING_POP",
    "_ASM",
];

/// Same-width macro-shaped stand-in for the `unsigned` keyword in functional casts.
pub(crate) const CAST_PLACEHOLDER: &str = "UNSIGN_T";

/// Keywords after which an ALL-CAPS identifier is a value, not a trailing attribute.
const NON_DECLARATOR_KEYWORDS: &[&str] = &[
    "return",
    "case",
    "goto",
    "throw",
    "sizeof",
    "else",
    "do",
    "new",
    "delete",
    "public",
    "private",
    "protected",
    "virtual",
    "typename",
    "class",
    "struct",
    "enum",
    "union",
    "using",
    "namespace",
    "co_return",
    "co_yield",
    "co_await",
    "and",
    "or",
    "not",
    "const",
    "volatile",
    "static",
    "constexpr",
    "inline",
    "extern",
    "operator",
    "decltype",
    "alignof",
    "noexcept",
    "template",
    "friend",
    "typedef",
    "explicit",
    "mutable",
    "if",
    "while",
    "for",
    "switch",
    "void",
    "bool",
    "char",
    "int",
    "long",
    "short",
    "float",
    "double",
    "signed",
    "unsigned",
];

/// Exact attribute macro names that take a parenthesized argument list.
const ARGUMENT_ATTRIBUTES: &[&str] = &[
    "__attribute__",
    "__declspec",
    "GUARDED_BY",
    "PT_GUARDED_BY",
    "ACQUIRED_AFTER",
    "ACQUIRED_BEFORE",
    "EXCLUSIVE_LOCKS_REQUIRED",
    "SHARED_LOCKS_REQUIRED",
    "LOCKS_EXCLUDED",
    "LOCK_RETURNED",
    "EXCLUSIVE_LOCK_FUNCTION",
    "SHARED_LOCK_FUNCTION",
    "EXCLUSIVE_TRYLOCK_FUNCTION",
    "SHARED_TRYLOCK_FUNCTION",
    "UNLOCK_FUNCTION",
    "ASSERT_EXCLUSIVE_LOCK",
    "ASSERT_SHARED_LOCK",
];

/// Attribute-macro suffixes that take a parenthesized argument list.
const ARGUMENT_SUFFIXES: &[&str] = &[
    "_DEPRECATED",
    "_VISIBILITY",
    "_GUARDED_BY",
    "_PT_GUARDED_BY",
    "_LOCKS_EXCLUDED",
    "_EXCLUSIVE_LOCKS_REQUIRED",
    "_SHARED_LOCKS_REQUIRED",
    "_EXCLUSIVE_LOCK_FUNCTION",
    "_SHARED_LOCK_FUNCTION",
    "_UNLOCK_FUNCTION",
    "_ASSERT_EXCLUSIVE_LOCK",
    "_ASSERT_SHARED_LOCK",
    "_ASM",
];

/// Returns `true` if the attribute macro `ident` is followed by its own argument list.
fn takes_arguments(ident: &str) -> bool {
    ARGUMENT_ATTRIBUTES.contains(&ident)
        || ARGUMENT_SUFFIXES
            .iter()
            .any(|suffix| ident.ends_with(suffix))
}

/// Rewrites macro tokens that make Tree-sitter misparse declarations, preserving byte
/// offsets and line numbers exactly.
///
/// Also returns the offsets of blanked definition macros (`SAMPLE_INLINE`, `FMT_FUNC`):
/// libraries put them on out-of-line definitions of functions declared in another header.
pub(crate) fn neutralize(source: &str) -> (Cow<'_, str>, Vec<usize>) {
    let mut scanner = Scanner {
        bytes: source.as_bytes(),
        out: None,
        pos: 0,
        prev_ident: None,
        definition_marks: Vec::new(),
        brace_depth: 0,
        paren_stack: Vec::new(),
        after_comma: false,
        saw_conditional: false,
    };
    scanner.run();
    if scanner.saw_conditional {
        blank_inline_conditionals(source.as_bytes(), &mut scanner.out);
    }
    let text = scanner.out.map_or(Cow::Borrowed(source), |buf| {
        Cow::Owned(String::from_utf8(buf).unwrap_or_else(|_err| source.to_owned()))
    });
    (text, scanner.definition_marks)
}

/// One open `#if` group seen by [`blank_inline_conditionals`].
struct Conditional {
    /// Byte range of the group's `#if` line.
    opening: (usize, usize),
    /// Brace depth when the `#if` line was seen.
    opening_depth: u32,
    /// Minimum brace depth reached inside the current branch (detects `} else {` inside `#if`).
    min_depth: u32,
    /// Whether no non-comment code line has been seen yet in the current branch.
    at_branch_start: bool,
    /// The group's directives are blanked (it sits inside an expression or statement).
    blanked: bool,
    /// The current branch is blanked too (a blanked group's `#elif`/`#else` branch).
    dropping: bool,
}

/// What [`scan_code_line`] tracks across the code lines outside blanked branches.
#[derive(Default)]
struct CodeState {
    /// Inside a `/* ... */` comment that continues on the next line.
    in_block_comment: bool,
    /// The last significant byte; `?` also stands for a `:` that continues an expression.
    last_significant: u8,
    /// `?` seen in the current statement without its `:`.
    open_ternaries: u32,
    /// Brace nesting depth.
    depth: u32,
}

impl CodeState {
    /// Returns `true` if the code so far stops in the middle of a statement or expression.
    const fn mid_statement(&self) -> bool {
        !matches!(self.last_significant, 0 | b';' | b'{' | b'}' | b')' | b':')
    }

    /// Returns `true` if the code so far stops inside a function body in the middle of a
    /// statement, such as after an `if (...)` header.
    const fn mid_body_statement(&self) -> bool {
        self.depth > 0 && !matches!(self.last_significant, 0 | b';' | b'{' | b'}' | b':')
    }
}

/// Keeps only the first branch of `#if` groups that split a statement or expression:
/// `s->status =\n#ifdef GZIP\n ... :\n#endif\n INIT_STATE;`, or alternative `if (...)`
/// headers sharing one body (`#ifdef A\n if (x)\n#else\n if (y)\n#endif\n {`).
///
/// Tree-sitter accepts conditional directives only between statements and declarations; one
/// inside an expression turns the rest of the file into an error node. Such a group's
/// directive lines and its later branches are overwritten with spaces, so the first branch
/// reads as plain code while every byte offset and line stays the same.
fn blank_inline_conditionals(src: &[u8], out: &mut Option<Vec<u8>>) {
    let mut groups: Vec<Conditional> = Vec::new();
    let mut state = CodeState::default();
    let mut line_start = 0_usize;
    while line_start < src.len() {
        let line_end = directive_end(src, line_start);
        let dropping = groups.iter().any(|group| group.dropping);
        let trimmed = trim_start(src, line_start, line_end);
        if !state.in_block_comment && src.get(trimmed) == Some(&b'#') {
            let blank = match directive_keyword(src, trimmed, line_end) {
                b"if" | b"ifdef" | b"ifndef" => {
                    let blanked = dropping || state.mid_statement();
                    groups.push(Conditional {
                        opening: (line_start, line_end),
                        opening_depth: state.depth,
                        min_depth: state.depth,
                        at_branch_start: true,
                        blanked,
                        dropping: false,
                    });
                    blanked
                }
                b"elif" | b"else" | b"elifdef" | b"elifndef" => {
                    groups.last_mut().is_some_and(|group| {
                        if !group.blanked
                            && !dropping
                            && (state.mid_body_statement()
                                || state.depth != group.opening_depth
                                || group.min_depth < group.opening_depth)
                        {
                            group.blanked = true;
                            blank_range(src, out, group.opening.0, group.opening.1);
                        }
                        group.at_branch_start = true;
                        group.dropping = group.blanked;
                        group.blanked
                    })
                }
                b"endif" => groups.pop().is_some_and(|group| {
                    if !group.blanked
                        && !dropping
                        && (state.mid_body_statement()
                            || state.depth != group.opening_depth
                            || group.min_depth < group.opening_depth)
                    {
                        blank_range(src, out, group.opening.0, group.opening.1);
                        true
                    } else {
                        group.blanked
                    }
                }),
                _ => false,
            };
            if blank || dropping {
                blank_range(src, out, line_start, line_end);
            }
        } else if dropping {
            blank_range(src, out, line_start, line_end);
        } else {
            mark_else_branch_conditional(
                src,
                src.get(trimmed..line_end).unwrap_or_default(),
                &state,
                &mut groups,
                out,
            );
            scan_code_line(
                src.get(line_start..line_end).unwrap_or_default(),
                &mut state,
                &mut groups,
            );
        }
        line_start = line_end.saturating_add(1);
    }
}

/// Blanks an `#if` group inside a function body when its branch starts with `else`,
/// such as `#ifdef WIDECHAR\n else if (...) ... \n#endif\n else { ... }`.
fn mark_else_branch_conditional(
    src: &[u8],
    trimmed_line: &[u8],
    state: &CodeState,
    groups: &mut [Conditional],
    out: &mut Option<Vec<u8>>,
) {
    if state.in_block_comment
        || trimmed_line.is_empty()
        || trimmed_line.starts_with(b"//")
        || trimmed_line.starts_with(b"/*")
    {
        return;
    }
    if let Some(group) = groups.last_mut() {
        if state.depth > 0
            && !group.blanked
            && group.at_branch_start
            && starts_with_keyword(trimmed_line, b"else")
        {
            group.blanked = true;
            blank_range(src, out, group.opening.0, group.opening.1);
        }
        group.at_branch_start = false;
    }
}

/// Returns `true` if `line` begins with `keyword` not immediately followed by an identifier byte.
fn starts_with_keyword(line: &[u8], keyword: &[u8]) -> bool {
    line.starts_with(keyword)
        && line
            .get(keyword.len())
            .copied()
            .is_none_or(|byte| !is_ident_continue(byte))
}

/// Returns the offset of the newline ending the (possibly `\`-continued) line at `start`.
fn directive_end(src: &[u8], start: usize) -> usize {
    let mut idx = start;
    while let Some(&byte) = src.get(idx) {
        if byte == b'\n' {
            let before = |back: usize| idx.checked_sub(back).and_then(|at| src.get(at)).copied();
            let continued =
                before(1) == Some(b'\\') || (before(1) == Some(b'\r') && before(2) == Some(b'\\'));
            if !continued {
                return idx;
            }
        }
        idx = idx.saturating_add(1);
    }
    idx
}

/// Returns the first offset in `start..end` that is not a space or tab.
fn trim_start(src: &[u8], start: usize, end: usize) -> usize {
    let mut idx = start;
    while idx < end
        && src
            .get(idx)
            .is_some_and(|&byte| matches!(byte, b' ' | b'\t' | b'\r'))
    {
        idx = idx.saturating_add(1);
    }
    idx
}

/// Returns the directive name after the `#` at `hash` (`ifdef`, `endif`, ...).
fn directive_keyword(src: &[u8], hash: usize, end: usize) -> &[u8] {
    let start = trim_start(src, hash.saturating_add(1), end);
    let mut stop = start;
    while stop < end && src.get(stop).copied().is_some_and(is_ident_continue) {
        stop = stop.saturating_add(1);
    }
    src.get(start..stop).unwrap_or_default()
}

/// Overwrites `start..end` with spaces, keeping newlines.
fn blank_range(src: &[u8], out: &mut Option<Vec<u8>>, start: usize, end: usize) {
    let buf = out.get_or_insert_with(|| src.to_vec());
    for slot in buf.get_mut(start..end).unwrap_or_default() {
        if *slot != b'\n' {
            *slot = b' ';
        }
    }
}

/// Advances `state` over one line of code, skipping comments and literals.
fn scan_code_line(line: &[u8], state: &mut CodeState, groups: &mut [Conditional]) {
    let mut idx = 0_usize;
    while let Some(&byte) = line.get(idx) {
        let next = line.get(idx.saturating_add(1)).copied().unwrap_or(0);
        if state.in_block_comment {
            if byte == b'*' && next == b'/' {
                state.in_block_comment = false;
                idx = idx.saturating_add(1);
            }
        } else if byte == b'/' && next == b'*' {
            state.in_block_comment = true;
            idx = idx.saturating_add(1);
        } else if byte == b'/' && next == b'/' {
            return;
        } else if byte == b'"' || byte == b'\'' {
            idx = idx.saturating_add(1);
            while let Some(&inner) = line.get(idx) {
                if inner == byte {
                    break;
                }
                let step = if inner == b'\\' { 2 } else { 1 };
                idx = idx.saturating_add(step);
            }
            state.last_significant = byte;
        } else if byte == b':' && next == b':' {
            state.last_significant = b'A';
            idx = idx.saturating_add(1);
        } else if byte.is_ascii_whitespace() {
            // Whitespace leaves the state unchanged.
        } else {
            let previous = mem::replace(&mut state.last_significant, byte);
            match byte {
                b'?' => state.open_ternaries = state.open_ternaries.saturating_add(1),
                // The `:` of a ternary or of a constructor's initializer list (`f() :`)
                // continues the construct; the `:` of a label ends a statement.
                b':' if state.open_ternaries > 0 || previous == b')' => {
                    state.open_ternaries = state.open_ternaries.saturating_sub(1);
                    state.last_significant = b'?';
                }
                b';' => state.open_ternaries = 0,
                b'{' => {
                    state.open_ternaries = 0;
                    state.depth = state.depth.saturating_add(1);
                }
                b'}' => {
                    state.open_ternaries = 0;
                    state.depth = state.depth.saturating_sub(1);
                    for group in groups.iter_mut() {
                        if state.depth < group.min_depth {
                            group.min_depth = state.depth;
                        }
                    }
                }
                _ => {}
            }
        }
        idx = idx.saturating_add(1);
    }
}

/// Single-pass lexer state over the source bytes.
struct Scanner<'src> {
    /// Original source bytes.
    bytes: &'src [u8],
    /// Lazily allocated rewritten output bytes (same length as `bytes`).
    out: Option<Vec<u8>>,
    /// Current byte offset.
    pos: usize,
    /// Previous identifier token (used for `class EXPORT_MACRO Name`).
    prev_ident: Option<(usize, usize)>,
    /// Offsets of blanked `*_INLINE` / `*_FUNC` definition macros.
    definition_marks: Vec<usize>,
    /// Current `{` brace nesting depth.
    brace_depth: u32,
    /// Stack of open `(` delimiters: `true` when opened as a call argument list inside a body.
    paren_stack: Vec<bool>,
    /// Whether the most recent significant token in the current call argument list was `,`.
    after_comma: bool,
    /// Whether the file contains at least one `#if` / `#ifdef` / `#ifndef` directive.
    saw_conditional: bool,
}

impl Scanner<'_> {
    /// Returns the byte at `idx`, or `0` past the end.
    fn at(&self, idx: usize) -> u8 {
        self.bytes.get(idx).copied().unwrap_or(0)
    }

    /// Returns `true` when currently inside a call argument list within a function body.
    fn in_call_args(&self) -> bool {
        self.paren_stack.last().copied().unwrap_or(false)
    }

    /// Main scanning loop.
    fn run(&mut self) {
        let mut line_start = true;
        while self.pos < self.bytes.len() {
            let byte = self.at(self.pos);
            if byte == b'\n' {
                line_start = true;
                self.pos = self.pos.saturating_add(1);
                continue;
            }
            if line_start && matches!(byte, b' ' | b'\t' | b'\r') {
                self.pos = self.pos.saturating_add(1);
                continue;
            }
            if line_start && byte == b'#' {
                self.skip_directive();
                continue;
            }
            let first_on_line = line_start;
            line_start = false;
            let next = self.at(self.pos.saturating_add(1));
            match byte {
                b'/' if next == b'/' => self.skip_until_newline(),
                b'/' if next == b'*' => self.skip_block_comment(),
                b'"' => {
                    self.prev_ident = None;
                    self.after_comma = false;
                    self.skip_quoted(b'"');
                }
                b'\'' => {
                    let prev = self.pos.checked_sub(1).map_or(0, |idx| self.at(idx));
                    if prev.is_ascii_alphanumeric() {
                        self.pos = self.pos.saturating_add(1);
                    } else {
                        self.after_comma = false;
                        self.skip_quoted(b'\'');
                    }
                }
                _ if is_ident_start(byte) => self.identifier(first_on_line),
                _ => self.punctuation(byte),
            }
        }
    }

    /// Advances over one non-identifier punctuation or whitespace byte, updating nesting state
    /// and blanking trailing pointer `*` tokens inside macro call arguments (`Proto *`).
    fn punctuation(&mut self, byte: u8) {
        match byte {
            b'{' => {
                self.brace_depth = self.brace_depth.saturating_add(1);
                self.prev_ident = None;
                self.after_comma = false;
            }
            b'}' => {
                self.brace_depth = self.brace_depth.saturating_sub(1);
                self.prev_ident = None;
                self.after_comma = false;
            }
            b'(' => {
                let is_call = self.brace_depth > 0
                    && self.prev_ident_is_plain()
                    && !self.is_function_param_list(self.pos);
                self.paren_stack.push(is_call);
                self.prev_ident = None;
                self.after_comma = false;
            }
            b')' => {
                let _: Option<bool> = self.paren_stack.pop();
                self.prev_ident = None;
                self.after_comma = false;
            }
            b'[' if self.at(self.pos.saturating_add(1)) == b'[' => {
                if let Some(end) = self.cpp_attr_end(self.pos) {
                    self.replace(self.pos, end, "");
                    self.pos = end;
                    self.prev_ident = None;
                    self.after_comma = false;
                    return;
                }
                self.prev_ident = None;
                self.after_comma = false;
            }
            b',' => {
                self.prev_ident = None;
                self.after_comma = self.brace_depth > 0;
            }
            b'*' if self.in_call_args() && self.prev_ident.is_some() => {
                if let Some(end) = self.trailing_stars_end(self.pos) {
                    self.replace(self.pos, end, "");
                    self.pos = end;
                    self.prev_ident = None;
                    self.after_comma = false;
                    return;
                }
                self.prev_ident = None;
                self.after_comma = false;
            }
            _ => {
                if !byte.is_ascii_whitespace() {
                    self.prev_ident = None;
                    self.after_comma = false;
                }
            }
        }
        self.pos = self.pos.saturating_add(1);
    }

    /// If `from` starts a run of `*` tokens (with optional spaces) immediately followed by
    /// `,` or `)` (a pointer-type macro argument like `Proto *` or `TString*`), returns the
    /// end offset of the `*` run.
    fn trailing_stars_end(&self, from: usize) -> Option<usize> {
        let mut idx = from;
        let mut saw_star = false;
        while idx < self.bytes.len() {
            match self.at(idx) {
                b'*' => {
                    saw_star = true;
                    idx = idx.saturating_add(1);
                }
                b' ' | b'\t' | b'\r' => idx = idx.saturating_add(1),
                _ => break,
            }
        }
        let next = self.next_significant(idx);
        (saw_star && matches!(next, b',' | b')')).then_some(idx)
    }

    /// Skips a preprocessor directive including `\`-continued lines.
    fn skip_directive(&mut self) {
        if !self.saw_conditional {
            let hash = self.pos;
            let mut kw_start = hash.saturating_add(1);
            while kw_start < self.bytes.len() && matches!(self.at(kw_start), b' ' | b'\t' | b'\r') {
                kw_start = kw_start.saturating_add(1);
            }
            if self
                .bytes
                .get(kw_start..)
                .is_some_and(|rest| rest.starts_with(b"if"))
            {
                let mut kw_end = kw_start;
                while kw_end < self.bytes.len() && is_ident_continue(self.at(kw_end)) {
                    kw_end = kw_end.saturating_add(1);
                }
                if matches!(
                    self.bytes.get(kw_start..kw_end),
                    Some(b"if" | b"ifdef" | b"ifndef")
                ) {
                    self.saw_conditional = true;
                }
            }
        }
        while self.pos < self.bytes.len() {
            let byte = self.at(self.pos);
            if byte == b'\n' {
                let prev = self.pos.checked_sub(1).map_or(0, |idx| self.at(idx));
                let prev2 = self.pos.checked_sub(2).map_or(0, |idx| self.at(idx));
                if prev != b'\\' && !(prev == b'\r' && prev2 == b'\\') {
                    return;
                }
            }
            self.pos = self.pos.saturating_add(1);
        }
    }

    /// Skips to (not past) the next newline.
    fn skip_until_newline(&mut self) {
        while self.pos < self.bytes.len() && self.at(self.pos) != b'\n' {
            self.pos = self.pos.saturating_add(1);
        }
    }

    /// Skips a `/* ... */` comment.
    fn skip_block_comment(&mut self) {
        self.pos = self.pos.saturating_add(2);
        while self.pos < self.bytes.len() {
            if self.at(self.pos) == b'*' && self.at(self.pos.saturating_add(1)) == b'/' {
                self.pos = self.pos.saturating_add(2);
                return;
            }
            self.pos = self.pos.saturating_add(1);
        }
    }

    /// Skips a string or character literal delimited by `quote`.
    fn skip_quoted(&mut self, quote: u8) {
        self.pos = self.pos.saturating_add(1);
        while self.pos < self.bytes.len() {
            let byte = self.at(self.pos);
            if byte == b'\\' {
                self.pos = self.pos.saturating_add(2);
                continue;
            }
            self.pos = self.pos.saturating_add(1);
            if byte == quote || byte == b'\n' {
                return;
            }
        }
    }

    /// Reads one identifier token and rewrites it when it is a known macro shape.
    fn identifier(&mut self, first_on_line: bool) {
        let start = self.pos;
        let first_byte = self.at(start);
        let mut end = start.saturating_add(1);
        while end < self.bytes.len() && is_ident_continue(self.at(end)) {
            end = end.saturating_add(1);
        }
        self.pos = end;
        let was_after_comma = self.after_comma;
        self.after_comma = false;

        // Fast path: lowercase identifiers can only match primitive-type macro args (after `,`
        // inside braces) or functional cast `unsigned(x)`. ~85% of C++ identifiers exit here.
        if first_byte.is_ascii_lowercase() {
            self.lowercase_identifier(start, end, was_after_comma);
            return;
        }

        let Some(ident) = self
            .bytes
            .get(start..end)
            .and_then(|raw| str::from_utf8(raw).ok())
        else {
            return;
        };

        let all_caps = is_all_caps_macro(ident);
        if !all_caps && !is_platform_attribute(ident) {
            self.prev_ident = Some((start, end));
            return;
        }

        let next = self.next_significant(end);

        if all_caps && let Some(ns) = namespace_begin(ident) {
            self.replace(start, end, &format!("namespace {ns} {{"));
        } else if all_caps && namespace_end(ident) {
            self.replace(start, end, "}");
        } else if all_caps
            && (next == b':' || self.prev_ident_is_namespace())
            && let Some(ns) = namespace_name(ident)
        {
            self.replace(start, end, &ns);
        } else if all_caps && ident.ends_with("_ENABLE_IF") && next == b'(' {
            let close = self.matching_paren(end);
            self.replace(start, close, "int");
            self.pos = close;
        } else if is_platform_attribute(ident) || (all_caps && has_attribute_suffix(ident)) {
            if ident.ends_with("_INLINE") || ident.ends_with("_FUNC") {
                self.definition_marks.push(start);
            }
            self.replace(start, end, "");
            if next == b'(' && takes_arguments(ident) {
                let close = self.matching_paren(end);
                self.replace(end, close, "");
                self.pos = close;
            }
        } else if all_caps && self.prev_ident_is_record_keyword() && next == b'(' {
            let close = self.matching_paren(end);
            if is_ident_start(self.next_significant(close)) {
                // `class ALIGN_AS(64) Foo`, `struct PACKED(8) Bar`.
                self.replace(start, close, "");
                self.pos = close;
            }
        } else if all_caps
            && ((self.prev_ident_is_record_keyword() && is_ident_start(next))
                || (self.prev_ident_is_plain() && matches!(next, b')' | b'{' | b';' | b','))
                || (ident.ends_with("_TRY") && next == b'{'))
        {
            // `class SAMPLE_API logger`, `unsigned x FMT_BUILTIN)`, `SAMPLE_TRY {`.
            self.replace(start, end, "");
        } else if all_caps
            && next == b'('
            && let Some((close, replacement)) = self.function_def_macro_rewrite(end)
        {
            // Two-argument function-definition macro (`DEFINE_FN(ret, Class::Method)(args) {`).
            self.replace(start, close, &replacement);
            self.pos = close;
        } else if first_on_line && all_caps && next == b'(' {
            // Statement-like macro invocation without a trailing `;` (`FMT_PRAGMA_GCC(x)`).
            let close = self.matching_paren(end);
            if self.rest_of_line_is_blank(close) {
                let open = self.next_significant_pos(end);
                if self.brace_depth > 0
                    && close > open.saturating_add(1)
                    && self.at(close.saturating_sub(1)) == b')'
                    && self.slice_has_call(open.saturating_add(1), close.saturating_sub(1))
                {
                    // Body-level statement macro wrapping a call (`DEBUG_ONLY(f())`): unwrap
                    // the macro name/parens into a semicolon-terminated statement so inner calls
                    // remain visible to the parser.
                    self.replace(start, open.saturating_add(1), "");
                    self.replace(close.saturating_sub(1), close, ";");
                    self.pos = open.saturating_add(1);
                } else {
                    self.replace(start, close, "");
                    self.pos = close;
                }
            } else {
                self.prev_ident = Some((start, end));
                return;
            }
        } else if first_on_line
            && self.prev_ident.is_none()
            && all_caps
            && self.rest_of_line_is_blank(end)
            && matches!(next, b'#' | b'a'..=b'z' | b'A'..=b'Z' | b'_')
        {
            // Standalone pragma/diagnostic/annotation macro on its own line.
            self.replace(start, end, "");
        } else {
            self.prev_ident = Some((start, end));
            return;
        }
        self.prev_ident = None;
    }

    /// Fast path for lowercase identifiers: only primitive-type macro arguments and `unsigned(x)`.
    fn lowercase_identifier(&mut self, start: usize, end: usize, was_after_comma: bool) {
        let raw = self.bytes.get(start..end).unwrap_or_default();
        if was_after_comma && self.brace_depth > 0 && is_primitive_type_bytes(raw) {
            let next = self.next_significant(end);
            if self.in_call_args()
                && let Some(arg_end) = self.primitive_macro_arg_end(end, next)
            {
                self.replace(start, arg_end, "0");
                self.pos = arg_end;
                self.prev_ident = None;
                return;
            }
            if self.is_followed_by_angle_scope(end) {
                self.replace(start, end, "0");
                self.prev_ident = None;
                return;
            }
        } else if raw == b"unsigned"
            && self.prev_ident.is_none()
            && self.next_significant(end) == b'('
        {
            // Functional cast `unsigned(x)` is not accepted by tree-sitter-cpp.
            self.replace(start, end, CAST_PLACEHOLDER);
            self.prev_ident = None;
            return;
        } else {
            // Ordinary lowercase identifier; fall through to record `prev_ident`.
        }
        self.prev_ident = Some((start, end));
    }

    /// Returns `true` if `from` is followed (ignoring whitespace) by `>::`, as in
    /// `std::is_same<Char, char>::value`.
    fn is_followed_by_angle_scope(&self, from: usize) -> bool {
        let mut idx = from;
        while idx < self.bytes.len() && matches!(self.at(idx), b' ' | b'\t' | b'\r' | b'\n') {
            idx = idx.saturating_add(1);
        }
        if self.at(idx) != b'>' {
            return false;
        }
        idx = idx.saturating_add(1);
        while idx < self.bytes.len() && matches!(self.at(idx), b' ' | b'\t' | b'\r' | b'\n') {
            idx = idx.saturating_add(1);
        }
        self.at(idx) == b':' && self.at(idx.saturating_add(1)) == b':'
    }

    /// If `from` starts a `[[...]]` attribute containing a macro or C++20 branch-hint
    /// attribute (`[[FMT_ZMIJ_UNLIKELY]]`, `[[likely]]`, `[[unlikely]]`), returns the byte
    /// offset just past the closing `]]`.
    fn cpp_attr_end(&self, from: usize) -> Option<usize> {
        let mut idx = from.saturating_add(2);
        while idx < self.bytes.len() && matches!(self.at(idx), b' ' | b'\t') {
            idx = idx.saturating_add(1);
        }
        let ident_start = idx;
        while idx < self.bytes.len() && is_ident_continue(self.at(idx)) {
            idx = idx.saturating_add(1);
        }
        let ident = self
            .bytes
            .get(ident_start..idx)
            .and_then(|raw| str::from_utf8(raw).ok())?;
        if !(is_all_caps_macro(ident) || matches!(ident, "likely" | "unlikely")) {
            return None;
        }
        while idx < self.bytes.len() && matches!(self.at(idx), b' ' | b'\t') {
            idx = idx.saturating_add(1);
        }
        (self.at(idx) == b']' && self.at(idx.saturating_add(1)) == b']')
            .then(|| idx.saturating_add(2))
    }

    /// Returns `true` when the `(` at `open_paren` opens a function parameter list rather
    /// than a call argument list (e.g. `void f(FILE*, bool) {}` or `auto g(F* f, int) -> R`).
    fn is_function_param_list(&self, open_paren: usize) -> bool {
        let close = self.matching_paren(open_paren);
        let mut idx = close;
        while idx < self.bytes.len() && matches!(self.at(idx), b' ' | b'\t' | b'\r' | b'\n') {
            idx = idx.saturating_add(1);
        }
        let after = self.at(idx);
        if matches!(after, b'{' | b':') {
            return true;
        }
        if after == b'-' && self.at(idx.saturating_add(1)) == b'>' {
            return true;
        }
        if is_ident_start(after) {
            let word_start = idx;
            while idx < self.bytes.len() && is_ident_continue(self.at(idx)) {
                idx = idx.saturating_add(1);
            }
            if let Some(word) = self
                .bytes
                .get(word_start..idx)
                .and_then(|raw| str::from_utf8(raw).ok())
                && (matches!(
                    word,
                    "const" | "noexcept" | "override" | "final" | "volatile" | "throw"
                ) || is_attribute_macro(word))
            {
                return true;
            }
        }
        after == b';' && self.prev_ident_preceded_by_type()
    }

    /// Returns `true` if `self.prev_ident` is immediately preceded by a return-type token
    /// (`void`, `int`, `*`, `&`, `>`), indicating a function prototype rather than a call.
    fn prev_ident_preceded_by_type(&self) -> bool {
        let Some((ident_start, _ident_end)) = self.prev_ident else {
            return false;
        };
        let mut idx = ident_start;
        while idx > 0 && matches!(self.at(idx.saturating_sub(1)), b' ' | b'\t' | b'\r' | b'\n') {
            idx = idx.saturating_sub(1);
        }
        if idx == 0 {
            return false;
        }
        let prev = self.at(idx.saturating_sub(1));
        if matches!(prev, b'*' | b'&') {
            return true;
        }
        if !is_ident_continue(prev) {
            return false;
        }
        let word_end = idx;
        while idx > 0 && is_ident_continue(self.at(idx.saturating_sub(1))) {
            idx = idx.saturating_sub(1);
        }
        self.bytes
            .get(idx..word_end)
            .and_then(|raw| str::from_utf8(raw).ok())
            .is_some_and(|word| {
                matches!(
                    word,
                    "void"
                        | "bool"
                        | "char"
                        | "short"
                        | "int"
                        | "long"
                        | "float"
                        | "double"
                        | "unsigned"
                        | "signed"
                        | "auto"
                        | "inline"
                        | "static"
                        | "virtual"
                        | "explicit"
                        | "constexpr"
                        | "friend"
                        | "extern"
                )
            })
    }

    /// Returns the end offset of a standalone primitive type macro argument (including any
    /// trailing `*` pointers), or `None` if followed by something other than `,` or `)`.
    fn primitive_macro_arg_end(&self, end: usize, next: u8) -> Option<usize> {
        if matches!(next, b',' | b')') {
            return Some(end);
        }
        if next == b'*' {
            return self.trailing_stars_end(end);
        }
        None
    }

    /// Returns the byte offset of the first non-whitespace byte at or after `from`.
    fn next_significant_pos(&self, from: usize) -> usize {
        let mut idx = from;
        while idx < self.bytes.len() && self.at(idx).is_ascii_whitespace() {
            idx = idx.saturating_add(1);
        }
        idx
    }

    /// Returns `true` if `self.bytes[start..end]` contains an identifier immediately followed
    /// (ignoring spaces) by `(`, skipping string/character literals and comments.
    fn slice_has_call(&self, start: usize, end: usize) -> bool {
        let mut idx = start;
        let limit = end.min(self.bytes.len());
        while idx < limit {
            let byte = self.at(idx);
            let next = if idx.saturating_add(1) < limit {
                self.at(idx.saturating_add(1))
            } else {
                0
            };
            if byte == b'/' && next == b'/' {
                while idx < limit && self.at(idx) != b'\n' {
                    idx = idx.saturating_add(1);
                }
            } else if byte == b'/' && next == b'*' {
                idx = idx.saturating_add(2);
                while idx.saturating_add(1) < limit
                    && !(self.at(idx) == b'*' && self.at(idx.saturating_add(1)) == b'/')
                {
                    idx = idx.saturating_add(1);
                }
                idx = idx.saturating_add(2);
            } else if byte == b'"' || byte == b'\'' {
                let quote = byte;
                idx = idx.saturating_add(1);
                while idx < limit {
                    let ch = self.at(idx);
                    if ch == b'\\' {
                        idx = idx.saturating_add(2);
                        continue;
                    }
                    idx = idx.saturating_add(1);
                    if ch == quote {
                        break;
                    }
                }
            } else if is_ident_start(byte) {
                while idx < limit && is_ident_continue(self.at(idx)) {
                    idx = idx.saturating_add(1);
                }
                let mut peek = idx;
                while peek < limit && self.at(peek).is_ascii_whitespace() {
                    peek = peek.saturating_add(1);
                }
                if peek < limit && self.at(peek) == b'(' {
                    return true;
                }
            } else {
                idx = idx.saturating_add(1);
            }
        }
        false
    }

    /// Rewrites a two-argument function-definition macro `MACRO(RetType, FuncName)(params) {`
    /// into `RetType FuncName` so the parser sees a regular C++ function/method definition.
    fn function_def_macro_rewrite(&self, after_ident: usize) -> Option<(usize, String)> {
        let open = self.next_significant_pos(after_ident);
        if self.at(open) != b'(' {
            return None;
        }
        let close = self.matching_paren(after_ident);
        if close <= open.saturating_add(2) || self.at(close.saturating_sub(1)) != b')' {
            return None;
        }
        let second_open = self.next_significant_pos(close);
        if self.at(second_open) != b'(' {
            return None;
        }
        let second_close = self.matching_paren(close);
        // Skip optional trailing member qualifiers (`const`, `noexcept`, `override`, `final`, `&`).
        let mut cursor = self.next_significant_pos(second_close);
        loop {
            if self.at(cursor) == b'{' {
                break;
            }
            if self.at(cursor) == b'&' {
                cursor = self.next_significant_pos(cursor.saturating_add(1));
                continue;
            }
            if is_ident_start(self.at(cursor)) {
                let mut kw_end = cursor.saturating_add(1);
                while kw_end < self.bytes.len() && is_ident_continue(self.at(kw_end)) {
                    kw_end = kw_end.saturating_add(1);
                }
                let kw = self.bytes.get(cursor..kw_end)?;
                if matches!(
                    kw,
                    b"const" | b"volatile" | b"noexcept" | b"override" | b"final"
                ) {
                    cursor = self.next_significant_pos(kw_end);
                    continue;
                }
            }
            return None;
        }
        let inner = str::from_utf8(
            self.bytes
                .get(open.saturating_add(1)..close.saturating_sub(1))?,
        )
        .ok()?;
        let parts = split_top_level(inner);
        let [raw_ret, raw_name] = parts.as_slice() else {
            return None;
        };
        let ret = raw_ret.split_whitespace().collect::<Vec<_>>().join(" ");
        let name = raw_name.split_whitespace().collect::<Vec<_>>().join("");
        if ret.is_empty()
            || name.is_empty()
            || !name
                .bytes()
                .all(|byte| is_ident_continue(byte) || byte == b':' || byte == b'~')
        {
            return None;
        }
        Some((close, format!("{ret} {name}")))
    }

    /// Returns `true` if the previous identifier was `namespace`.
    fn prev_ident_is_namespace(&self) -> bool {
        self.prev_ident
            .is_some_and(|(start, end)| self.bytes.get(start..end) == Some(b"namespace"))
    }

    /// Returns `true` if the previous identifier was `class`, `struct`, or `union`.
    fn prev_ident_is_record_keyword(&self) -> bool {
        self.prev_ident.is_some_and(|(start, end)| {
            matches!(
                self.bytes.get(start..end),
                Some(b"class" | b"struct" | b"union")
            )
        })
    }

    /// Returns `true` if the previous adjacent token is a non-keyword identifier.
    fn prev_ident_is_plain(&self) -> bool {
        self.prev_ident.is_some_and(|(start, end)| {
            self.bytes
                .get(start..end)
                .and_then(|raw| str::from_utf8(raw).ok())
                .is_some_and(|prev| !NON_DECLARATOR_KEYWORDS.contains(&prev))
        })
    }

    /// Returns `true` if only whitespace or a `//` comment follows `from` on its line.
    fn rest_of_line_is_blank(&self, from: usize) -> bool {
        let mut idx = from;
        while idx < self.bytes.len() {
            match self.at(idx) {
                b'\n' => return true,
                b' ' | b'\t' | b'\r' => idx = idx.saturating_add(1),
                b'/' => return self.at(idx.saturating_add(1)) == b'/',
                _ => return false,
            }
        }
        true
    }

    /// Returns the first non-whitespace byte at or after `from` (or `0`).
    fn next_significant(&self, from: usize) -> u8 {
        let mut idx = from;
        while idx < self.bytes.len() && matches!(self.at(idx), b' ' | b'\t' | b'\r' | b'\n') {
            idx = idx.saturating_add(1);
        }
        self.at(idx)
    }

    /// Returns the offset just past the `)` matching the first `(` at or after `from`.
    fn matching_paren(&self, from: usize) -> usize {
        let mut idx = from;
        while idx < self.bytes.len() && self.at(idx) != b'(' {
            idx = idx.saturating_add(1);
        }
        let mut depth: u32 = 0;
        while idx < self.bytes.len() {
            match self.at(idx) {
                b'(' => depth = depth.saturating_add(1),
                b')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return idx.saturating_add(1);
                    }
                }
                _ => {}
            }
            idx = idx.saturating_add(1);
        }
        idx
    }

    /// Overwrites `start..end` with `replacement` padded with spaces (newlines kept).
    fn replace(&mut self, start: usize, end: usize, replacement: &str) {
        let width = end.saturating_sub(start);
        if replacement.len() > width {
            return;
        }
        let out = self.out.get_or_insert_with(|| self.bytes.to_vec());
        let mut repl = replacement.bytes();
        for idx in start..end {
            let Some(slot) = out.get_mut(idx) else {
                return;
            };
            if *slot == b'\n' {
                continue;
            }
            *slot = repl.next().unwrap_or(b' ');
        }
    }
}

/// Returns `true` if `ident` is a C/C++ primitive type keyword that cannot appear as a
/// standalone value expression in a call argument list.
const fn is_primitive_type_bytes(ident: &[u8]) -> bool {
    matches!(
        ident,
        b"int" | b"char" | b"short" | b"long" | b"float" | b"double" | b"bool" | b"void"
    )
}

/// Returns `true` for `[A-Za-z_]`.
const fn is_ident_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

/// Returns `true` for `[A-Za-z0-9_]`.
const fn is_ident_continue(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// Returns `true` if `ident` looks like a macro name (`ALL_CAPS_WITH_UNDERSCORE`).
pub(crate) fn is_all_caps_macro(ident: &str) -> bool {
    let bytes = ident.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if bytes.len() < 3 || !(first.is_ascii_uppercase() || first == b'_') {
        return false;
    }
    let mut has_underscore = first == b'_';
    for &byte in bytes.get(1..).unwrap_or_default() {
        match byte {
            b'_' => has_underscore = true,
            b'A'..=b'Z' | b'0'..=b'9' => {}
            _ => return false,
        }
    }
    has_underscore
}

/// Returns `true` if `ident` is a well-known platform calling-convention, linkage, or
/// Clang thread-safety attribute macro.
fn is_platform_attribute(ident: &str) -> bool {
    matches!(
        ident,
        "JNIEXPORT"
            | "JNICALL"
            | "JNIIMPORT"
            | "WINAPI"
            | "APIENTRY"
            | "CALLBACK"
            | "__cdecl"
            | "__stdcall"
            | "__fastcall"
            | "__declspec"
            | "__attribute__"
            | "LOCKABLE"
            | "SCOPED_LOCKABLE"
            | "NO_THREAD_SAFETY_ANALYSIS"
            | "GUARDED_BY"
            | "PT_GUARDED_BY"
            | "ACQUIRED_AFTER"
            | "ACQUIRED_BEFORE"
            | "EXCLUSIVE_LOCKS_REQUIRED"
            | "SHARED_LOCKS_REQUIRED"
            | "LOCKS_EXCLUDED"
            | "LOCK_RETURNED"
            | "EXCLUSIVE_LOCK_FUNCTION"
            | "SHARED_LOCK_FUNCTION"
            | "EXCLUSIVE_TRYLOCK_FUNCTION"
            | "SHARED_TRYLOCK_FUNCTION"
            | "UNLOCK_FUNCTION"
            | "ASSERT_EXCLUSIVE_LOCK"
            | "ASSERT_SHARED_LOCK"
            | "NOINLINE"
            | "ALWAYS_INLINE"
            | "FORCEINLINE"
            | "NORETURN"
            | "NODISCARD"
            | "MAYBE_UNUSED"
    )
}

/// Returns `true` if `ident` ends with one of [`ATTRIBUTE_SUFFIXES`].
fn has_attribute_suffix(ident: &str) -> bool {
    ATTRIBUTE_SUFFIXES
        .iter()
        .any(|suffix| ident.len() > suffix.len() && ident.ends_with(suffix))
}

/// Returns `true` if `ident` is an attribute-like macro that should be blanked.
pub(crate) fn is_attribute_macro(ident: &str) -> bool {
    if is_platform_attribute(ident) {
        return true;
    }
    is_all_caps_macro(ident) && has_attribute_suffix(ident)
}

/// Returns the lowercase macro prefix (e.g. `"sample"`) of a `PREFIX` + `suffix` macro.
fn macro_prefix(ident: &str, suffixes: &[&str]) -> Option<String> {
    if !is_all_caps_macro(ident) {
        return None;
    }
    suffixes.iter().find_map(|suffix| {
        ident
            .strip_suffix(suffix)
            .filter(|prefix| !prefix.is_empty() && !prefix.contains('_'))
            .map(str::to_ascii_lowercase)
    })
}

/// `SAMPLE_NAMESPACE_BEGIN` / `FMT_BEGIN_NAMESPACE` -> `Some("sample")` / `Some("fmt")`.
fn namespace_begin(ident: &str) -> Option<String> {
    macro_prefix(ident, &["_NAMESPACE_BEGIN", "_BEGIN_NAMESPACE"])
}

/// `SAMPLE_NAMESPACE_END` / `FMT_END_NAMESPACE`.
fn namespace_end(ident: &str) -> bool {
    macro_prefix(ident, &["_NAMESPACE_END", "_END_NAMESPACE"]).is_some()
}

/// `SAMPLE_NAMESPACE` (used as `SAMPLE_NAMESPACE::level`) -> `Some("sample")`.
fn namespace_name(ident: &str) -> Option<String> {
    macro_prefix(ident, &["_NAMESPACE"])
}

/// Builds a source of the same layout as `source` in which every function-like macro
/// body becomes the body of a function starting at its `#define`, and all else is blank.
///
/// `bodies` holds sorted `(define start, body start, body end)` offsets. Line breaks are
/// kept, so spans parsed from the result are spans in `source`; line continuations and
/// `#` / `##` operators become spaces. Bodies with unbalanced brackets are skipped, since
/// they would swallow the bodies after them.
pub(crate) fn body_source(source: &str, bodies: &[(usize, usize, usize)]) -> String {
    const OPEN: &[u8] = b"void f(){";
    const NEXT: &[u8] = b";}void f(){";
    let bytes = source.as_bytes();
    let mut out: Vec<u8> = bytes
        .iter()
        .map(|&byte| if byte == b'\n' { byte } else { b' ' })
        .collect();
    let mut open = false;
    for &(define, start, end) in bodies {
        let prefix = if open { NEXT } else { OPEN };
        let (Some(body), Some(slot)) = (
            bytes.get(start..end),
            out.get_mut(define..define.saturating_add(prefix.len())),
        ) else {
            continue;
        };
        if start.saturating_sub(define) < prefix.len() || !balanced(body) {
            continue;
        }
        slot.copy_from_slice(prefix);
        open = true;
        for (offset, &byte) in body.iter().enumerate() {
            let continuation =
                byte == b'\\' && matches!(body.get(offset.saturating_add(1)), Some(b'\n' | b'\r'));
            if let Some(cell) = out.get_mut(start.saturating_add(offset)) {
                *cell = if continuation || byte == b'#' {
                    b' '
                } else {
                    byte
                };
            }
        }
    }
    if open {
        out.extend_from_slice(b"\n;}");
    }
    String::from_utf8(out).unwrap_or_default()
}

/// Returns `true` if the brackets of a macro body (outside literals) balance.
fn balanced(body: &[u8]) -> bool {
    let mut depth: i64 = 0;
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    for &byte in body {
        if let Some(open) = quote {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == open {
                quote = None;
            } else {
                // Inside a literal.
            }
            continue;
        }
        match byte {
            b'"' | b'\'' => quote = Some(byte),
            b'(' | b'[' | b'{' => depth = depth.saturating_add(1),
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0 && quote.is_none()
}

#[cfg(test)]
mod tests {
    use super::neutralize;

    #[test]
    fn rewrites_macros_preserving_offsets() {
        let source = concat!(
            "#define SAMPLE_INLINE inline\n",
            "SAMPLE_NAMESPACE_BEGIN\n",
            "class SAMPLE_API logger {};\n",
            "SAMPLE_INLINE void f() SAMPLE_NOEXCEPT { auto s = \"SAMPLE_INLINE\"; }\n",
            "template <typename T, FMT_ENABLE_IF(is_x<T>::value)> void g();\n",
            "SAMPLE_NAMESPACE_END\n",
        );
        let (out, _marks) = neutralize(source);
        assert_eq!(out.len(), source.len());
        assert!(out.contains("#define SAMPLE_INLINE inline\n"));
        assert!(out.contains("namespace sample {"));
        assert!(out.contains("class            logger"));
        assert!(out.contains("              void f()                 {"));
        assert!(out.contains("\"SAMPLE_INLINE\""));
        assert!(out.contains("template <typename T, int"));
        assert_eq!(out.lines().count(), source.lines().count());
    }

    #[test]
    fn keeps_the_first_branch_of_conditionals_inside_expressions() {
        let source = concat!(
            "void f(void) {\n",
            "    s = a ? b :\n",
            "#ifdef GZIP\n",
            "        c ? d :\n",
            "#else\n",
            "        e ? g :\n",
            "#endif\n",
            "        h;\n",
            "#ifdef X\n",
            "    x();\n",
            "#else\n",
            "    y();\n",
            "#endif\n",
            "#ifdef Y\n",
            "    if (a)\n",
            "#else\n",
            "    if (b)\n",
            "#endif\n",
            "    { z(); }\n",
            "}\n",
        );
        let (out, _marks) = neutralize(source);
        assert_eq!(out.len(), source.len());
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.get(2).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(3).map(|line| line.trim()), Some("c ? d :"));
        assert_eq!(lines.get(5).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(6).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(8), Some(&"#ifdef X"));
        assert_eq!(lines.get(11).map(|line| line.trim()), Some("y();"));
        assert_eq!(lines.get(13).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(14).map(|line| line.trim()), Some("if (a)"));
        assert_eq!(lines.get(16).map(|line| line.trim()), Some(""));
    }

    #[test]
    fn blanks_thread_safety_annotations_preserving_offsets() {
        let source = concat!(
            "class LOCKABLE Mutex {\n",
            "  void Lock() EXCLUSIVE_LOCK_FUNCTION() { mu_.lock(); }\n",
            "  void Unlock() UNLOCK_FUNCTION() { mu_.unlock(); }\n",
            "  void AssertHeld() ASSERT_EXCLUSIVE_LOCK() {}\n",
            "};\n",
            "class DBImpl {\n",
            "  void Recover() EXCLUSIVE_LOCKS_REQUIRED(mutex_);\n",
            "  port::CondVar cv_ GUARDED_BY(mutex_);\n",
            "};\n",
        );
        let (out, _marks) = neutralize(source);
        assert_eq!(out.len(), source.len());
        assert_eq!(out.lines().count(), source.lines().count());
        assert!(out.contains("class          Mutex {"));
        assert!(!out.contains("GUARDED_BY"));
        assert!(!out.contains("EXCLUSIVE_LOCK_FUNCTION"));
        assert!(!out.contains("UNLOCK_FUNCTION"));
        assert!(!out.contains("ASSERT_EXCLUSIVE_LOCK"));
        assert!(!out.contains("EXCLUSIVE_LOCKS_REQUIRED"));
    }

    #[test]
    fn blanks_unclosed_branch_and_else_conditionals_inside_bodies() {
        let source = concat!(
            "void f(int a, int b) {\n",
            "#ifndef FORCE_STATIC\n",
            "    if (a)\n",
            "#endif\n",
            "        x();\n",
            "#ifdef FORCE_STORED\n",
            "    if (a) {\n",
            "#else\n",
            "    if (b) {\n",
            "#endif\n",
            "        y();\n",
            "    }\n",
            "    if (a)\n",
            "        x();\n",
            "#ifdef WIDECHAR\n",
            "    else if (b)\n",
            "        y();\n",
            "#endif\n",
            "    else {\n",
            "        z();\n",
            "    }\n",
            "}\n",
        );
        let (out, _marks) = neutralize(source);
        assert_eq!(out.len(), source.len());
        assert_eq!(out.lines().count(), source.lines().count());
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.get(1).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(3).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(5).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(6).map(|line| line.trim()), Some("if (a) {"));
        assert_eq!(lines.get(8).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(9).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(14).map(|line| line.trim()), Some(""));
        assert_eq!(lines.get(15).map(|line| line.trim()), Some("else if (b)"));
        assert_eq!(lines.get(17).map(|line| line.trim()), Some(""));
    }

    #[test]
    fn neutralizes_diagnostic_macros_and_type_macro_args() {
        let source = concat!(
            "SAMPLE_DIAGNOSTIC_PUSH\n",
            "SAMPLE_IGNORE_WARNING(\"-Wnull-dereference\")\n",
            "int count() { return 0; }\n",
            "SAMPLE_DIAGNOSTIC_POP\n",
            "void f(int, char *);\n",
            "void run(void *L) {\n",
            "    checknum(S, int, 1, \"int\");\n",
            "    luaM_reallocvector(L, p, 0, n, char);\n",
            "    luaM_reallocvector(L, p, 0, n, TString*);\n",
            "    luaM_growvector(L, p, n, sz, Proto *, 10, \"fn\");\n",
            "    int prod = a * b;\n",
            "}\n",
        );
        let (out, _marks) = neutralize(source);
        assert_eq!(out.len(), source.len());
        assert_eq!(out.lines().count(), source.lines().count());
        assert!(!out.contains("SAMPLE_DIAGNOSTIC_PUSH"));
        assert!(!out.contains("SAMPLE_DIAGNOSTIC_POP"));
        assert!(out.contains("void f(int, char *);"));
        assert!(out.contains("checknum(S, 0  , 1, \"int\");"));
        assert!(out.contains("luaM_reallocvector(L, p, 0, n, 0   );"));
        assert!(out.contains("luaM_reallocvector(L, p, 0, n, TString );"));
        assert!(out.contains("luaM_growvector(L, p, n, sz, Proto  , 10, \"fn\");"));
        assert!(out.contains("int prod = a * b;"));
    }

    #[test]
    fn preserves_calls_inside_body_statement_macros() {
        let source = concat!(
            "SAMPLE_PRAGMA(\"ignored\")\n",
            "void run(int x) {\n",
            "    DEBUG_ONLY(check_it(x))\n",
            "    NOT_RELEASE(log_value(get_val()))\n",
            "    PLAIN_MARKER(42)\n",
            "}\n",
        );
        let (out, _marks) = neutralize(source);
        assert_eq!(out.len(), source.len());
        assert_eq!(out.lines().count(), source.lines().count());
        assert!(!out.contains("SAMPLE_PRAGMA"));
        assert!(out.contains("check_it(x);"));
        assert!(out.contains("log_value(get_val());"));
        assert!(!out.contains("PLAIN_MARKER"));
    }
}
