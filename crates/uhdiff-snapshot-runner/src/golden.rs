//! Golden-edge mode: checks a hand-curated `goldens/<repo>.edges` file against the DAGs
//! `uhdiff dag` builds for the repository, and reports every directive that fails.
//!
//! One directive per line, `<layer> <op> <from> -> <to>`, with `#` comment lines:
//!
//! - `+`: the edge exists and is certain.
//! - `~`: the edge exists, possible or certain.
//! - `-`: no certain edge exists (a possible one is fine).
//! - `!`: no edge exists at all.
//!
//! An edge exists when the DAG has a direct edge `from -> to` (an SCC edge counts by its
//! `from_member`/`to_member`, `intra_scc_edges` included), or when a call `from -> X`
//! reaches `to` along one or more `override` edges (the graph's dispatch design: a call
//! binds to the declaration, whose override edges reach the implementations).

use alloc::collections::{BTreeMap, BTreeSet};
use core::fmt;

use serde_json::Value;

/// Which `uhdiff dag --layer` a directive is checked against.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Layer {
    /// The call DAG.
    Calls,
    /// The type DAG.
    Types,
}

impl Layer {
    /// The `--layer` argument value.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Calls => "calls",
            Self::Types => "types",
        }
    }
}

/// What a directive asserts about its edge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Op {
    /// `+`: exists as certain.
    Certain,
    /// `~`: exists, possible or certain.
    Exists,
    /// `-`: not certain (absent or possible).
    NotCertain,
    /// `!`: absent.
    Absent,
}

impl Op {
    /// The directive symbol.
    const fn symbol(self) -> char {
        match self {
            Self::Certain => '+',
            Self::Exists => '~',
            Self::NotCertain => '-',
            Self::Absent => '!',
        }
    }
}

/// One parsed line of a goldens file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Directive {
    /// 1-based line number in the goldens file.
    line: usize,
    /// Layer the edge lives in.
    layer: Layer,
    /// Assertion.
    op: Op,
    /// Caller (or referencing type) node id.
    from: String,
    /// Callee (or referenced type) node id.
    to: String,
}

impl Directive {
    /// Layer the directive is checked against.
    pub(crate) const fn layer(&self) -> Layer {
        self.layer
    }
}

impl fmt::Display for Directive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} {} {} -> {}",
            self.layer.as_str(),
            self.op.symbol(),
            self.from,
            self.to
        )
    }
}

/// Parses a goldens file, collecting every malformed line rather than stopping at the first.
pub(crate) fn parse(name: &str, src: &str) -> Result<Vec<Directive>, String> {
    let mut directives = Vec::new();
    let mut errors = Vec::new();
    for (idx, raw) in src.lines().enumerate() {
        let line = idx.saturating_add(1);
        let text = raw.trim();
        if text.is_empty() || text.starts_with('#') {
            continue;
        }
        match parse_line(line, text) {
            Ok(directive) => directives.push(directive),
            Err(err) => errors.push(format!("{name}:{line}: {err}: `{text}`")),
        }
    }
    if errors.is_empty() {
        Ok(directives)
    } else {
        Err(errors.join("\n"))
    }
}

/// Parses one non-comment line.
fn parse_line(line: usize, text: &str) -> Result<Directive, String> {
    let mut parts = text.splitn(3, char::is_whitespace);
    let layer = match parts.next() {
        Some("calls") => Layer::Calls,
        Some("types") => Layer::Types,
        _ => return Err("layer must be `calls` or `types`".to_owned()),
    };
    let op = match parts.next() {
        Some("+") => Op::Certain,
        Some("~") => Op::Exists,
        Some("-") => Op::NotCertain,
        Some("!") => Op::Absent,
        _ => return Err("op must be one of `+ ~ - !`".to_owned()),
    };
    let rest = parts.next().unwrap_or("");
    let Some((from, to)) = rest.split_once(" -> ") else {
        return Err("expected `<from> -> <to>`".to_owned());
    };
    let (from_id, to_id) = (from.trim(), to.trim());
    if from_id.is_empty() || to_id.is_empty() || to_id.contains(" -> ") {
        return Err("expected exactly one `<from> -> <to>`".to_owned());
    }
    Ok(Directive {
        line,
        layer,
        op,
        from: from_id.to_owned(),
        to: to_id.to_owned(),
    })
}

/// How an edge was found, and whether it is certain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Found {
    /// Whether the edge (every hop of the path) is certain.
    certain: bool,
    /// `direct` or `call+override`.
    via: &'static str,
}

/// Member-level adjacency of one DAG, ready for golden lookups.
#[derive(Debug, Default)]
pub(crate) struct EdgeIndex {
    /// Every node id and SCC member name.
    nodes: BTreeSet<String>,
    /// `(from, to)` -> whether any such edge is certain.
    direct: BTreeMap<(String, String), bool>,
    /// Non-override successors: `from` -> `to` -> certain.
    calls: BTreeMap<String, BTreeMap<String, bool>>,
    /// Override successors: declaration -> implementation -> certain.
    overrides: BTreeMap<String, BTreeMap<String, bool>>,
}

impl EdgeIndex {
    /// Indexes `dag` (the JSON of one `uhdiff dag` run).
    pub(crate) fn from_dag(dag: &Value) -> Self {
        let mut index = Self::default();
        for node in array(dag, "nodes") {
            if let Some(id) = node.get("id").and_then(Value::as_str) {
                let _new = index.nodes.insert(id.to_owned());
            }
            for member in array(node, "members") {
                if let Some(name) = member.as_str() {
                    let _new = index.nodes.insert(name.to_owned());
                }
            }
        }
        for edge in array(dag, "edges").chain(array(dag, "intra_scc_edges")) {
            index.add_edge(edge);
        }
        index
    }

    /// Records one JSON edge under its member names (and its node ids, if they differ).
    fn add_edge(&mut self, edge: &Value) {
        let field = |key: &str| edge.get(key).and_then(Value::as_str);
        let (Some(from), Some(to)) = (field("from"), field("to")) else {
            return;
        };
        let certain = field("confidence").is_none_or(|conf| conf == "certain");
        let is_override = field("dispatch") == Some("override");
        let member_from = field("from_member").unwrap_or(from);
        let member_to = field("to_member").unwrap_or(to);
        for (src, dst) in [(member_from, member_to), (from, to)] {
            let slot = self
                .direct
                .entry((src.to_owned(), dst.to_owned()))
                .or_insert(false);
            *slot = *slot || certain;
            let adjacency = if is_override {
                &mut self.overrides
            } else {
                &mut self.calls
            };
            let succ = adjacency
                .entry(src.to_owned())
                .or_default()
                .entry(dst.to_owned())
                .or_insert(false);
            *succ = *succ || certain;
        }
    }

    /// Whether `id` names a node or SCC member.
    fn has_node(&self, id: &str) -> bool {
        self.nodes.contains(id)
    }

    /// Finds `from -> to`: certain beats possible, direct beats a dispatch path.
    fn find(&self, from: &str, to: &str) -> Option<Found> {
        let direct = self.direct.get(&(from.to_owned(), to.to_owned())).copied();
        if direct == Some(true) {
            return Some(Found {
                certain: true,
                via: "direct edge",
            });
        }
        if self.via_dispatch(from, to, true) {
            return Some(Found {
                certain: true,
                via: "call + override path",
            });
        }
        if direct.is_some() {
            return Some(Found {
                certain: false,
                via: "direct edge",
            });
        }
        self.via_dispatch(from, to, false).then_some(Found {
            certain: false,
            via: "call + override path",
        })
    }

    /// Whether `from -call-> X -override->+ to`, using only certain hops if `certain_only`.
    fn via_dispatch(&self, from: &str, to: &str, certain_only: bool) -> bool {
        let usable = |(_, certain): &(&String, &bool)| !certain_only || **certain;
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut todo: Vec<&str> = self
            .calls
            .get(from)
            .into_iter()
            .flatten()
            .filter(usable)
            .map(|(succ, _)| succ.as_str())
            .collect();
        while let Some(decl) = todo.pop() {
            if !seen.insert(decl) {
                continue;
            }
            for (imp, certain) in self.overrides.get(decl).into_iter().flatten() {
                if certain_only && !*certain {
                    continue;
                }
                if imp == to {
                    return true;
                }
                todo.push(imp.as_str());
            }
        }
        false
    }
}

/// Iterates a JSON array field (empty when absent).
fn array<'json>(value: &'json Value, key: &str) -> impl Iterator<Item = &'json Value> {
    value
        .get(key)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
}

/// Checks every directive against `index`, returning one message per failure.
pub(crate) fn check(name: &str, directives: &[&Directive], index: &EdgeIndex) -> Vec<String> {
    let mut failures = Vec::new();
    for directive in directives {
        let at = format!("{name}:{}: `{directive}`", directive.line);
        // Both ends must name real nodes, or an absent-edge line whose `to` id is stale
        // (renamed, or a moved `#line` suffix) passes without checking anything. External
        // `ext::` targets are exempt: the DAG lists no nodes for them.
        let to_checked = !directive.to.starts_with("ext::");
        let ends = [
            (directive.from.as_str(), true),
            (directive.to.as_str(), to_checked),
        ];
        let missing: Vec<&str> = ends
            .into_iter()
            .filter(|&(id, checked)| checked && !index.has_node(id))
            .map(|(id, _)| id)
            .collect();
        if !missing.is_empty() {
            for id in missing {
                failures.push(format!(
                    "{at}: node `{id}` is not in the {} DAG (renamed id?)",
                    directive.layer.as_str()
                ));
            }
            continue;
        }
        let found = index.find(&directive.from, &directive.to);
        let problem = match (directive.op, found) {
            (Op::Certain | Op::Exists, None) => Some("edge is missing".to_owned()),
            (Op::Certain, Some(hit)) if !hit.certain => {
                Some(format!("edge is only possible (via {})", hit.via))
            }
            (Op::NotCertain, Some(hit)) if hit.certain => {
                Some(format!("false edge is back as certain (via {})", hit.via))
            }
            (Op::Absent, Some(hit)) => Some(format!(
                "false edge is back as {} (via {})",
                if hit.certain { "certain" } else { "possible" },
                hit.via
            )),
            _ => None,
        };
        if let Some(why) = problem {
            failures.push(format!("{at}: {why}"));
        }
    }
    failures
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::{EdgeIndex, check, parse};

    fn dag() -> serde_json::Value {
        json!({
            "nodes": [
                {"id": "a", "members": ["a"]},
                {"id": "b", "members": ["b"]},
                {"id": "scc::m1", "members": ["m1", "m2"]},
                {"id": "I.run", "members": ["I.run"]},
                {"id": "J.run", "members": ["J.run"]},
                {"id": "C.run", "members": ["C.run"]},
                {"id": "p", "members": ["p"]},
                {"id": "q", "members": ["q"]}
            ],
            "edges": [
                {"from": "a", "to": "b", "dispatch": "direct"},
                {"from": "a", "to": "scc::m1", "to_member": "m2", "dispatch": "direct"},
                {"from": "a", "to": "I.run", "dispatch": "dynamic_dispatch"},
                {"from": "I.run", "to": "J.run", "dispatch": "override"},
                {"from": "J.run", "to": "C.run", "dispatch": "override"},
                {"from": "p", "to": "q", "dispatch": "direct",
                 "confidence": "possible", "reason": "decorated"},
                {"from": "p", "to": "I.run", "dispatch": "dynamic_dispatch",
                 "confidence": "possible", "reason": "decorated"}
            ],
            "intra_scc_edges": [
                {"from": "m1", "to": "m2", "dispatch": "direct"},
                {"from": "m2", "to": "m2", "dispatch": "direct"}
            ]
        })
    }

    fn run(src: &str) -> Vec<String> {
        let directives = parse("t.edges", src).expect("parses");
        let refs: Vec<_> = directives.iter().collect();
        check("t.edges", &refs, &EdgeIndex::from_dag(&dag()))
    }

    #[test]
    fn direct_edges() {
        assert_eq!(
            run("calls + a -> b\ncalls ~ a -> b\n# comment\n\ncalls ! b -> a"),
            Vec::<String>::new()
        );
        let fails = run("calls + b -> a\ncalls - a -> b\ncalls ! a -> b");
        assert_eq!(fails.len(), 3, "{fails:?}");
        assert!(fails[0].contains("t.edges:1:") && fails[0].contains("missing"));
        assert!(fails[1].contains("t.edges:2:") && fails[1].contains("certain"));
    }

    #[test]
    fn scc_members() {
        assert_eq!(
            run("calls + a -> m2\ncalls + a -> scc::m1\ncalls + m1 -> m2\ncalls + m2 -> m2"),
            Vec::<String>::new()
        );
        assert_eq!(run("calls ! m2 -> m2\ncalls + a -> m1").len(), 2);
    }

    #[test]
    fn override_paths() {
        assert_eq!(
            run("calls + a -> J.run\ncalls + a -> C.run"),
            Vec::<String>::new()
        );
        let fails = run("calls ! a -> C.run\ncalls + b -> C.run");
        assert_eq!(fails.len(), 2, "{fails:?}");
        assert!(fails[0].contains("call + override path"));
    }

    #[test]
    fn possible_versus_certain() {
        assert_eq!(
            run("calls ~ p -> q\ncalls - p -> q\ncalls ~ p -> C.run\ncalls - p -> C.run"),
            Vec::<String>::new()
        );
        let fails = run("calls + p -> q\ncalls ! p -> q\ncalls + p -> C.run");
        assert_eq!(fails.len(), 3, "{fails:?}");
        assert!(fails[0].contains("only possible"));
        assert!(fails[1].contains("back as possible"));
    }

    #[test]
    fn unknown_nodes_and_bad_lines() {
        let fails = run("calls - nope -> a");
        assert!(fails[0].contains("not in the calls DAG"), "{fails:?}");
        let stale = run("calls ! a -> stale#12\ncalls ! a -> ext::gone");
        assert_eq!(stale.len(), 1, "{stale:?}");
        assert!(
            stale[0].contains("`stale#12` is not in the calls DAG"),
            "{stale:?}"
        );
        let err = parse("t.edges", "calls + a b\nedges + a -> b\ncalls ? a -> b").expect_err("bad");
        assert_eq!(err.lines().count(), 3, "{err}");
    }
}
