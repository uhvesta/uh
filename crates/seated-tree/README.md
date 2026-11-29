# seated-tree

A batch-oriented Rust runtime for compiled [tree-sitter](https://tree-sitter.github.io/tree-sitter/) grammars.

## Why it exists

The fastest way to make a parser faster is to do less work.

Upstream `tree-sitter` is designed for editors and language servers that need sub-millisecond incremental re-parses on every keystroke. Maintaining incremental edit state, per-node reference counts, and mutable subtree structures is essential in an editor, but it is pure overhead for a batch CLI tool that users run intentionally on a commit, PR, or checkout.

`seated-tree` loads standard compiled `tree-sitter-*` grammar tables and external scanners via FFI, while optimizing the runtime for one-shot batch parsing:

- **No incrementality overhead**: drops incremental re-parse tracking, edit trees, and per-node refcounting so the parser only does the work needed to build a single immutable syntax tree.
- **Arena (bump) allocation**: allocates syntax nodes contiguously in bump arenas instead of scattered heap allocations, improving cache locality during traversal and making teardown O(1).
- **SIMD-accelerated scanning**: uses SIMD on hot byte-scanning paths (such as line/whitespace and token scanning) where appropriate.
- **Standard grammar compatibility**: works directly with unmodified upstream `tree-sitter-*` grammars and their external scanners.
