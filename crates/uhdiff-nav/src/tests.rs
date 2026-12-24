//! Tests for [`Index`], built from small working trees on disk.

use core::sync::atomic::{AtomicUsize, Ordering};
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
    assert_eq!(short_name("A.java::A.go#12"), "go");
    assert_eq!(short_name("A.java::A.go#12#7"), "go");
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

/// An index of `files`, in a tree of their own.
fn index_of(files: &[(&str, &str)]) -> Index {
    static TREES: AtomicUsize = AtomicUsize::new(0);
    let label = format!("tree{}", TREES.fetch_add(1, Ordering::Relaxed));
    let tree = Tree::new(&label, files);
    Index::build(&tree.0).expect("index")
}

/// Where the name `name` on `line` of `file` goes, resolved, as `file:line`.
fn places(index: &Index, file: &str, line: u32, name: &str) -> Vec<String> {
    let found = index
        .reference(file, line, name)
        .unwrap_or_else(|| panic!("{name} on line {line} of {file}: {:?}", index.references()));
    found
        .targets
        .iter()
        .filter_map(|&at| index.definitions().get(at))
        .map(|def| format!("{}:{}", def.file, def.start_line))
        .collect()
}

/// An external test package that shares its directory with the package it tests, and stores
/// that package's own function under the function's own name.
#[test]
fn a_go_test_that_stores_the_function_it_tests() {
    let index = index_of(&[
        ("go.mod", "module example.com/m\n\ngo 1.21\n"),
        ("foo/foo.go", "package foo\n\nfunc New() int { return 1 }\n"),
        (
            "foo/foo_test.go",
            "package foo_test\n\nimport \"example.com/m/foo\"\n\nvar New = foo.New\n",
        ),
        (
            "bar/bar.go",
            "package bar\n\nimport \"example.com/m/foo\"\n\nfunc Use() int { return foo.New() }\n",
        ),
    ]);
    assert_eq!(places(&index, "bar/bar.go", 5, "New"), ["foo/foo.go:3"]);
}

/// Two modules whose exported values are each other's.
#[test]
fn values_that_lead_back_to_each_other() {
    let python = index_of(&[
        ("a.py", "import b\nf = b.f\n"),
        ("b.py", "import a\nf = a.f\n"),
        ("c.py", "import a\ndef g():\n    a.f()\n"),
    ]);
    assert_eq!(python.named("g").count(), 1);
    let typescript = index_of(&[
        ("a.ts", "import * as b from './b';\nexport const f = b.f;\n"),
        ("b.ts", "import * as a from './a';\nexport const f = a.f;\n"),
        (
            "c.ts",
            "import * as a from './a';\nexport function g() { a.f(); }\n",
        ),
    ]);
    assert_eq!(typescript.named("g").count(), 1);
}

/// A library call whose argument is the same library call, at the head of a chain.
#[test]
fn a_java_call_nested_in_itself() {
    let index = index_of(&[
        (
            "U.java",
            "import java.util.*;\nimport java.util.stream.*;\nclass U {\n  void f(A a, A b, A c) {\n    \
             Stream.concat(Stream.concat(a.xs(), b.xs()), c.xs()).map(x -> x).toList();\n    \
             Optional.of(Optional.of(a.xs())).get();\n  }\n}\n",
        ),
        (
            "A.java",
            "import java.util.stream.*;\nclass A {\n  Stream<String> xs() { return null; }\n}\n",
        ),
    ]);
    assert_eq!(places(&index, "U.java", 5, "xs"), ["A.java:3"]);
}

/// Aliases that name themselves, and a chain long enough that asking for its receiver's type
/// three times at each call would take hours.
#[test]
fn swift_aliases_and_long_chains_end() {
    let chain = ".font(.title)".repeat(40);
    let index = index_of(&[(
        "a.swift",
        &format!(
            "struct S {{ typealias Body = Body.Content }}\ntypealias A = B.X\ntypealias B = A.X\n\
             func view(a: A) {{ Text(\"x\"){chain} }}\n"
        ),
    )]);
    assert_eq!(index.named("view").count(), 1);
}

/// Rust's usual layout: each link of a chain on a line of its own.
#[test]
fn a_link_of_a_chain_is_on_its_own_line() {
    let lib = "struct Job;\nstruct Other;\nimpl Job {\n    fn start() -> Job { Job }\n    \
               fn retry(self) -> Job { self }\n    fn run(self) {}\n}\nimpl Other {\n    \
               fn retry(self) {}\n}\nfn go() {\n    Job::start()\n        .retry()\n        \
               .retry()\n        .run();\n}\n";
    let index = index_of(&[("src/lib.rs", lib)]);
    assert_eq!(places(&index, "src/lib.rs", 12, "start"), ["src/lib.rs:4"]);
    assert_eq!(places(&index, "src/lib.rs", 13, "retry"), ["src/lib.rs:5"]);
    assert_eq!(places(&index, "src/lib.rs", 14, "retry"), ["src/lib.rs:5"]);
    assert_eq!(places(&index, "src/lib.rs", 15, "run"), ["src/lib.rs:6"]);
}

/// A link after an argument that takes lines of its own, and one inside another call's
/// brackets. A name inside the argument isn't the chain's.
#[test]
fn a_chain_goes_on_after_an_argument_over_several_lines() {
    let lib = "struct Job;\nimpl Job {\n    fn with(self, f: impl Fn(Job)) -> Job { self }\n    \
               fn run(self) {}\n}\nfn go(job: Job) {\n    job.with(|j| {\n        \
               other.run();\n    })\n    .run();\n    take(job\n        .run());\n}\n\
               fn take(x: ()) {}\n";
    let index = index_of(&[("src/lib.rs", lib)]);
    assert_eq!(places(&index, "src/lib.rs", 10, "run"), ["src/lib.rs:4"]);
    assert_eq!(places(&index, "src/lib.rs", 12, "run"), ["src/lib.rs:4"]);
    assert_eq!(index.reference("src/lib.rs", 8, "run"), None);
}

/// Overloads share a name, so each keeps it.
#[test]
fn overloads_go_by_their_name() {
    let index = index_of(&[(
        "A.java",
        "class A {\n  void go(int x) {}\n  void go(String s) {}\n  void use() {\n    go(1);\n  }\n}\n",
    )]);
    assert_eq!(index.named("go").count(), 2);
    assert_eq!(places(&index, "A.java", 5, "go"), ["A.java:2"]);
}

/// The name written at a call may not be the function's own.
#[test]
fn aliases_and_constructors_go_by_what_is_written() {
    let index = index_of(&[
        (
            "src/lib.rs",
            "mod util;\nuse util::retry as again;\nfn go() {\n    again();\n}\n",
        ),
        ("src/util.rs", "pub fn retry() {}\n"),
        (
            "app/shop.ts",
            "export class Shop {\n  constructor() {}\n}\nexport function open() {\n  return new Shop();\n}\n",
        ),
    ]);
    assert_eq!(places(&index, "src/lib.rs", 4, "again"), ["src/util.rs:1"]);
    assert_eq!(places(&index, "app/shop.ts", 5, "Shop"), ["app/shop.ts:2"]);
}

/// Code at the top of a module calls things too.
#[test]
fn names_in_module_level_code_resolve() {
    let index = index_of(&[
        ("a.py", "from b import setup\n\nsetup()\n"),
        ("b.py", "def setup():\n    pass\n"),
        ("c.py", "def setup():\n    pass\n"),
    ]);
    assert_eq!(places(&index, "a.py", 3, "setup"), ["b.py:1"]);
}

/// A crate whose root re-exports every module by a glob, and whose modules import the root by
/// one, as GPUI's do: looking for a name that isn't there must not walk every path through
/// them, which takes minutes with this many.
#[test]
fn modules_that_import_each_other_by_globs() {
    let modules: Vec<String> = (0..60_u32).map(|at| format!("m{at}")).collect();
    let root: String = modules
        .iter()
        .flat_map(|name| [format!("mod {name};\n"), format!("pub use {name}::*;\n")])
        .collect();
    let mut files: Vec<(String, String)> = vec![("src/lib.rs".to_owned(), root)];
    for name in &modules {
        files.push((
            format!("src/{name}.rs"),
            format!(
                "use crate::*;\npub use crate::generated::*;\npub fn f_{name}() {{\n    \
                 crate::nowhere();\n    crate::f_m3();\n}}\n"
            ),
        ));
    }
    let borrowed: Vec<(&str, &str)> = files
        .iter()
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect();
    let index = index_of(&borrowed);
    assert_eq!(places(&index, "src/m9.rs", 5, "f_m3"), ["src/m3.rs:3"]);
}
