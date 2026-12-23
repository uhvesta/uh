//! Tests for [`Index`], built from small working trees on disk.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;

use super::{DefinitionKind, Index, short_name};

/// A fresh directory under the system temp dir, removed on drop.
#[derive(Debug)]
struct Tree(PathBuf);

impl Tree {
    /// Writes `files` (`(relative path, contents)`) into a new directory.
    fn new(label: &str, files: &[(&str, &str)]) -> Self {
        let root = env::temp_dir().join(format!("uhdiff-nav-{label}-{}", process::id()));
        drop(fs::remove_dir_all(&root));
        for &(rel, text) in files {
            let path = root.join(rel);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).expect("create dir");
            }
            fs::write(&path, text).expect("write file");
        }
        Self(root)
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

const LIB: &str = "mod retry;\n\
pub struct Engine {\n\
    pub tries: Tries,\n\
}\n\
\n\
pub enum Tries {\n\
    Once,\n\
    Many(u32),\n\
}\n\
\n\
impl Engine {\n\
    pub fn sync(&self) {\n\
        retry::retry();\n\
        self.copy();\n\
    }\n\
\n\
    fn copy(&self) {}\n\
}\n";

const RETRY: &str = "pub fn retry() {}\n\
\n\
pub fn copy() {}\n";

#[test]
fn types_and_functions_are_definitions_with_their_kinds() {
    let tree = Tree::new("kinds", &[("src/lib.rs", LIB), ("src/retry.rs", RETRY)]);
    let index = Index::build(&tree.0).expect("index");
    let found: Vec<(&str, &str, &str, u32)> = index
        .definitions()
        .iter()
        .map(|def| {
            (
                def.name.as_str(),
                def.kind.as_str(),
                def.file.as_str(),
                def.start_line,
            )
        })
        .collect();
    for want in [
        ("Engine", "struct", "src/lib.rs", 2),
        ("Tries", "enum", "src/lib.rs", 6),
        ("sync", "function", "src/lib.rs", 12),
        ("copy", "function", "src/lib.rs", 17),
        ("retry", "function", "src/retry.rs", 1),
        ("copy", "function", "src/retry.rs", 3),
    ] {
        assert!(found.contains(&want), "{want:?} missing from {found:?}");
    }
    assert!(DefinitionKind::Enum.is_type());
    assert!(!DefinitionKind::Function.is_type());
}

#[test]
fn a_resolved_call_goes_to_the_function_it_runs_not_every_function_of_that_name() {
    let tree = Tree::new("calls", &[("src/lib.rs", LIB), ("src/retry.rs", RETRY)]);
    let index = Index::build(&tree.0).expect("index");

    // `self.copy()` on line 14 runs Engine's own copy, not retry.rs's.
    let copy = index.definition("src/lib.rs", 14, "copy");
    assert_eq!(copy.len(), 1, "{copy:?}");
    assert_eq!(
        copy.first().map(|def| (def.file.as_str(), def.start_line)),
        Some(("src/lib.rs", 17))
    );
    assert!(index.reference("src/lib.rs", 14, "copy").is_some());

    let retry = index.definition("src/lib.rs", 13, "retry");
    assert_eq!(
        retry
            .iter()
            .map(|def| (def.file.as_str(), def.start_line))
            .collect::<Vec<_>>(),
        [("src/retry.rs", 1)]
    );

    // A field's type is a resolved reference too.
    let tries = index.definition("src/lib.rs", 3, "Tries");
    assert_eq!(
        tries.first().map(|def| (def.kind, def.start_line)),
        Some((DefinitionKind::Enum, 6))
    );
}

#[test]
fn an_unresolved_name_falls_back_to_every_definition_of_it_same_file_first() {
    let tree = Tree::new("names", &[("src/lib.rs", LIB), ("src/retry.rs", RETRY)]);
    let index = Index::build(&tree.0).expect("index");

    // A comment or a word uhdiff did not bind: both copies, this file's first.
    let both = index.definition("src/retry.rs", 1, "copy");
    assert_eq!(
        both.iter()
            .map(|def| (def.file.as_str(), def.start_line))
            .collect::<Vec<_>>(),
        [("src/retry.rs", 3), ("src/lib.rs", 17)]
    );
    // On its own definition line, the definition itself is left out when there are others.
    let other = index.definition("src/retry.rs", 3, "copy");
    assert_eq!(
        other
            .iter()
            .map(|def| (def.file.as_str(), def.start_line))
            .collect::<Vec<_>>(),
        [("src/lib.rs", 17)]
    );
    assert_eq!(
        index
            .definition("src/lib.rs", 1, "nothing_has_this_name")
            .len(),
        0
    );
}

#[test]
fn short_names_drop_paths_owners_and_nesting() {
    assert_eq!(short_name("src/a.rs::Engine.retry"), "retry");
    assert_eq!(short_name("src/a.rs::retry"), "retry");
    assert_eq!(short_name("pkg/Outer$Inner"), "Inner");
    assert_eq!(short_name("plain"), "plain");
}

#[test]
fn a_test_is_marked_and_the_code_it_tests_is_not() {
    let lib = "pub fn retry() {}\n\
\n\
#[cfg(test)]\n\
mod tests {\n\
    use super::retry;\n\
\n\
    #[test]\n\
    fn it_retries() {\n\
        retry();\n\
    }\n\
}\n";
    let tree = Tree::new(
        "tests",
        &[
            ("src/lib.rs", lib),
            ("tests/whole.rs", "#[test]\nfn the_whole_thing() {}\n"),
        ],
    );
    let index = Index::build(&tree.0).expect("index");
    let marked: Vec<(&str, bool)> = index
        .definitions()
        .iter()
        .map(|def| (def.name.as_str(), def.is_test))
        .collect();
    assert_eq!(
        marked,
        [
            ("retry", false),
            ("it_retries", true),
            ("the_whole_thing", true)
        ]
    );
}

#[test]
fn calls_inside_a_recursive_group_resolve_too() {
    let lib = "fn ping(n: u32) {\n    pong(n);\n}\n\nfn pong(n: u32) {\n    ping(n);\n}\n\nfn down(n: u32) {\n    down(n - 1);\n}\n";
    let tree = Tree::new("recursion", &[("src/lib.rs", lib)]);
    let index = Index::build(&tree.0).expect("index");
    for (line, name, at) in [(2, "pong", 5), (6, "ping", 1), (10, "down", 9)] {
        let found = index.reference("src/lib.rs", line, name).expect(name);
        let starts: Vec<u32> = found
            .targets
            .iter()
            .filter_map(|&idx| index.definitions().get(idx))
            .map(|def| def.start_line)
            .collect();
        assert_eq!(starts, [at], "{name} on line {line}");
    }
}
