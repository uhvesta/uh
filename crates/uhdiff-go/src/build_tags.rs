//! Operating systems a Go file builds for: `_GOOS` / `_GOOS_GOARCH` file name suffixes plus
//! `//go:build` (or legacy `// +build`) constraints.

/// Every `GOOS` value the Go toolchain recognizes in file names and build tags.
const KNOWN_OS: &[&str] = &[
    "aix",
    "android",
    "darwin",
    "dragonfly",
    "freebsd",
    "hurd",
    "illumos",
    "ios",
    "js",
    "linux",
    "nacl",
    "netbsd",
    "openbsd",
    "plan9",
    "solaris",
    "wasip1",
    "windows",
    "zos",
];

/// Operating systems the `unix` build tag stands for.
const UNIX_OS: &[&str] = &[
    "aix",
    "android",
    "darwin",
    "dragonfly",
    "freebsd",
    "hurd",
    "illumos",
    "ios",
    "linux",
    "netbsd",
    "openbsd",
    "solaris",
];

/// Every `GOARCH` value the Go toolchain recognizes in file names.
const KNOWN_ARCH: &[&str] = &[
    "386",
    "amd64",
    "amd64p32",
    "arm",
    "armbe",
    "arm64",
    "arm64be",
    "loong64",
    "mips",
    "mipsle",
    "mips64",
    "mips64le",
    "mips64p32",
    "mips64p32le",
    "ppc",
    "ppc64",
    "ppc64le",
    "riscv",
    "riscv64",
    "s390",
    "s390x",
    "sparc",
    "sparc64",
    "wasm",
];

/// The build tag that, by convention, no build sets: `//go:build ignore` keeps a file (a
/// `go generate` helper, a scratch program run alone with `go run`) out of its package.
const IGNORE_TAG: &str = "ignore";

/// Whether the file's build constraint fails on every operating system whatever the other
/// tags are (`//go:build ignore`, `// +build ignore`): the go tool never builds it into its
/// package.
pub(crate) fn never_builds(source: &str) -> bool {
    constraint_expr(source)
        .is_some_and(|expr| KNOWN_OS.iter().all(|os| expr.eval(os) == Some(false)))
}

/// Returns the operating systems `rel_path` builds for, or an empty list when it builds for
/// every one (or its constraints cannot be satisfied at all).
pub(crate) fn os_tags(rel_path: &str, source: &str) -> Vec<String> {
    let name_os = file_name_os(rel_path);
    let constraint = constraint_expr(source);
    if name_os.is_none() && constraint.is_none() {
        return Vec::new();
    }
    let matching: Vec<String> = KNOWN_OS
        .iter()
        .filter(|os| name_os.is_none_or(|tag| tag_holds(tag, os)))
        .filter(|os| {
            constraint
                .as_ref()
                .is_none_or(|expr| expr.eval(os) != Some(false))
        })
        .map(|os| (*os).to_owned())
        .collect();
    if matching.len() == KNOWN_OS.len() {
        return Vec::new();
    }
    matching
}

/// Whether the build tag `tag` is satisfied when building for operating system `os`
/// (`linux` also holds on `android`, `solaris` on `illumos`, `darwin` on `ios`).
fn tag_holds(tag: &str, os: &str) -> bool {
    tag == os
        || matches!(
            (tag, os),
            ("linux", "android") | ("solaris", "illumos") | ("darwin", "ios")
        )
}

/// Returns the `GOOS` a file name constrains its file to (`foo_windows.go`,
/// `foo_linux_amd64_test.go`), following `go/build`'s `goodOSArchFile`.
fn file_name_os(rel_path: &str) -> Option<&str> {
    let file = rel_path.rsplit('/').next().unwrap_or(rel_path);
    let base = file.strip_suffix(".go").unwrap_or(file);
    let stem = base.strip_suffix("_test").unwrap_or(base);
    // Everything before the first `_` is ignored: `linux.go` is unconstrained.
    let (_, suffix) = stem.split_once('_')?;
    let mut parts = suffix.rsplit('_');
    let last = parts.next()?;
    if KNOWN_ARCH.contains(&last) {
        return parts.next().filter(|os| KNOWN_OS.contains(os));
    }
    KNOWN_OS.contains(&last).then_some(last)
}

/// A parsed build constraint.
#[derive(Debug)]
enum Expr {
    /// A build tag.
    Tag(String),
    /// Negation.
    Not(Box<Self>),
    /// Conjunction.
    And(Vec<Self>),
    /// Disjunction.
    Or(Vec<Self>),
}

impl Expr {
    /// Evaluates the constraint for `os`: `Some(true)` / `Some(false)` when it holds or fails
    /// whatever the other (architecture, version, custom) tags are, `None` when that depends
    /// on them.
    fn eval(&self, os: &str) -> Option<bool> {
        match self {
            Self::Tag(tag) => {
                if tag == IGNORE_TAG {
                    Some(false)
                } else if tag == "unix" {
                    Some(UNIX_OS.contains(&os))
                } else if KNOWN_OS.contains(&tag.as_str()) {
                    Some(tag_holds(tag, os))
                } else {
                    None
                }
            }
            Self::Not(inner) => inner.eval(os).map(|value| !value),
            Self::And(terms) => {
                let values: Vec<Option<bool>> = terms.iter().map(|term| term.eval(os)).collect();
                if values.contains(&Some(false)) {
                    Some(false)
                } else if values.iter().all(|value| *value == Some(true)) {
                    Some(true)
                } else {
                    None
                }
            }
            Self::Or(terms) => {
                let values: Vec<Option<bool>> = terms.iter().map(|term| term.eval(os)).collect();
                if values.contains(&Some(true)) {
                    Some(true)
                } else if values.iter().all(|value| *value == Some(false)) {
                    Some(false)
                } else {
                    None
                }
            }
        }
    }
}

/// Reads the file's build constraint from the comments above its `package` clause: the
/// `//go:build` line, else the conjunction of all legacy `// +build` lines.
fn constraint_expr(source: &str) -> Option<Expr> {
    let mut plus_lines = Vec::new();
    let mut in_block_comment = false;
    for raw_line in source.lines() {
        let line = raw_line.trim();
        if in_block_comment {
            in_block_comment = !line.contains("*/");
            continue;
        }
        if line.is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("/*") {
            in_block_comment = !rest.contains("*/");
            continue;
        }
        let Some(comment) = line.strip_prefix("//") else {
            break;
        };
        if let Some(expr) = comment.strip_prefix("go:build") {
            return parse_go_build(expr);
        }
        if let Some(options) = comment.trim_start().strip_prefix("+build") {
            plus_lines.push(parse_plus_build(options));
        }
    }
    (!plus_lines.is_empty()).then_some(Expr::And(plus_lines))
}

/// Parses one legacy `// +build` line: space-separated options are OR'd, comma-separated
/// terms within an option are AND'd, `!` negates a term.
fn parse_plus_build(options: &str) -> Expr {
    Expr::Or(
        options
            .split_whitespace()
            .map(|option| {
                Expr::And(
                    option
                        .split(',')
                        .map(|term| {
                            term.strip_prefix('!').map_or_else(
                                || Expr::Tag(term.to_owned()),
                                |tag| Expr::Not(Box::new(Expr::Tag(tag.to_owned()))),
                            )
                        })
                        .collect(),
                )
            })
            .collect(),
    )
}

/// A token of a `//go:build` expression.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    /// A build tag.
    Tag(String),
    /// `!`.
    Not,
    /// `&&`.
    And,
    /// `||`.
    Or,
    /// `(`.
    Open,
    /// `)`.
    Close,
}

/// Splits a `//go:build` expression into tokens, or `None` on unexpected characters.
fn tokenize(expr: &str) -> Option<Vec<Token>> {
    let mut tokens = Vec::new();
    let mut chars = expr.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            ' ' | '\t' => {}
            '!' => tokens.push(Token::Not),
            '(' => tokens.push(Token::Open),
            ')' => tokens.push(Token::Close),
            '&' => {
                if chars.next() != Some('&') {
                    return None;
                }
                tokens.push(Token::And);
            }
            '|' => {
                if chars.next() != Some('|') {
                    return None;
                }
                tokens.push(Token::Or);
            }
            _ if ch.is_alphanumeric() || ch == '_' || ch == '.' => {
                let mut tag = String::from(ch);
                while let Some(next) =
                    chars.next_if(|next| next.is_alphanumeric() || *next == '_' || *next == '.')
                {
                    tag.push(next);
                }
                tokens.push(Token::Tag(tag));
            }
            _ => return None,
        }
    }
    Some(tokens)
}

/// Parses a `//go:build` expression; `None` when it is malformed.
fn parse_go_build(expr: &str) -> Option<Expr> {
    let mut tokens = tokenize(expr)?;
    tokens.reverse();
    let mut parser = Parser { tokens };
    let parsed = parser.or()?;
    parser.tokens.is_empty().then_some(parsed)
}

/// Recursive-descent parser over `//go:build` tokens.
#[derive(Debug)]
struct Parser {
    /// Remaining tokens, last token first (so `pop` yields the next one).
    tokens: Vec<Token>,
}

impl Parser {
    /// Consumes the next token if it equals `token`.
    fn eat(&mut self, token: &Token) -> bool {
        if self.tokens.last() == Some(token) {
            drop(self.tokens.pop());
            true
        } else {
            false
        }
    }

    /// Parses `or := and ('||' and)*`.
    fn or(&mut self) -> Option<Expr> {
        let mut terms = vec![self.and()?];
        while self.eat(&Token::Or) {
            terms.push(self.and()?);
        }
        Some(Expr::Or(terms))
    }

    /// Parses `and := unary ('&&' unary)*`.
    fn and(&mut self) -> Option<Expr> {
        let mut terms = vec![self.unary()?];
        while self.eat(&Token::And) {
            terms.push(self.unary()?);
        }
        Some(Expr::And(terms))
    }

    /// Parses `unary := '!' unary | '(' or ')' | tag`.
    fn unary(&mut self) -> Option<Expr> {
        match self.tokens.pop()? {
            Token::Not => Some(Expr::Not(Box::new(self.unary()?))),
            Token::Open => {
                let inner = self.or()?;
                self.eat(&Token::Close).then_some(inner)
            }
            Token::Tag(tag) => Some(Expr::Tag(tag)),
            Token::And | Token::Or | Token::Close => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::os_tags;

    /// The tags of a file that builds for every operating system.
    const ANYWHERE: [&str; 0] = [];

    #[test]
    fn file_name_suffixes_constrain_the_os() {
        assert_eq!(os_tags("pkg/foo_windows.go", "package p\n"), ["windows"]);
        assert_eq!(
            os_tags("pkg/foo_linux_amd64_test.go", "package p\n"),
            ["android", "linux"]
        );
        assert_eq!(
            os_tags("pkg/foo_darwin.go", "package p\n"),
            ["darwin", "ios"]
        );
        assert_eq!(os_tags("pkg/foo_amd64.go", "package p\n"), ANYWHERE);
        assert_eq!(os_tags("pkg/linux.go", "package p\n"), ANYWHERE);
        assert_eq!(os_tags("pkg/foo_unix.go", "package p\n"), ANYWHERE);
    }

    #[test]
    fn go_build_constraints_expand_groups() {
        let unix = os_tags("a/x.go", "//go:build unix\n\npackage p\n");
        assert!(unix.contains(&"linux".to_owned()));
        assert!(unix.contains(&"darwin".to_owned()));
        assert!(!unix.contains(&"windows".to_owned()));
        assert_eq!(
            os_tags(
                "a/x.go",
                "// Copyright\n\n//go:build !windows && !unix\n\npackage p\n"
            ),
            ["js", "nacl", "plan9", "wasip1", "zos"]
        );
        assert_eq!(
            os_tags(
                "a/x.go",
                "//go:build (linux || darwin) && amd64\npackage p\n"
            ),
            ["android", "darwin", "ios", "linux"]
        );
        assert_eq!(
            os_tags("a/x.go", "//go:build cgo || go1.21\npackage p\n"),
            ANYWHERE
        );
        assert_eq!(
            os_tags("a/x.go", "//go:build !linux || amd64\npackage p\n"),
            ANYWHERE
        );
    }

    #[test]
    fn legacy_plus_build_lines_and_file_names_intersect() {
        assert_eq!(
            os_tags(
                "a/x.go",
                "// +build linux darwin\n// +build !android\n\npackage p\n"
            ),
            ["darwin", "ios", "linux"]
        );
        assert_eq!(
            os_tags("a/x_linux.go", "//go:build !android\npackage p\n"),
            ["linux"]
        );
        // Constraints after the package clause are ordinary comments.
        assert_eq!(
            os_tags("a/x.go", "package p\n//go:build windows\n"),
            ANYWHERE
        );
    }
}
