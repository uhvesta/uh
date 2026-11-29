#!/usr/bin/env python3
"""
Black-box functional boundary test suite for `uhdiff`.

Constructs realistic synthetic multi-file Go repositories on disk (with `go.mod`,
`git` history for diff/bridge tests, etc.), spawns `uhdiff` as a CLI subprocess,
and validates both universal DAG invariants and Go-specific correctness.

Usage:
    python3 scripts/test_boundary.py
    python3 scripts/test_boundary.py --milestone go-1
    python3 scripts/test_boundary.py --bin ./target/debug/uhdiff --verbose
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path
from typing import Any


# ---------------------------------------------------------------------------
# Helpers: synthetic repo builder, git runner, CLI runner, invariant checker
# ---------------------------------------------------------------------------


def write_repo(root: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        full = root / rel
        full.parent.mkdir(parents=True, exist_ok=True)
        full.write_text(content, encoding="utf-8")


def run_git(root: Path, *args: str) -> str:
    env = os.environ.copy()
    env.setdefault("GIT_AUTHOR_NAME", "uhdiff-test")
    env.setdefault("GIT_AUTHOR_EMAIL", "test@uhdiff.local")
    env.setdefault("GIT_COMMITTER_NAME", "uhdiff-test")
    env.setdefault("GIT_COMMITTER_EMAIL", "test@uhdiff.local")
    p = subprocess.run(
        ["git", "-C", str(root), *args],
        env=env,
        capture_output=True,
        text=True,
    )
    if p.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {p.stderr}")
    return p.stdout.strip()


def run_cli(
    bin_path: str,
    args: list[str],
    *,
    stdin_data: str | None = None,
    expect_rc: int | None = 0,
) -> tuple[int, str, str]:
    p = subprocess.run(
        [bin_path, *args],
        input=stdin_data,
        capture_output=True,
        text=True,
    )
    if expect_rc is not None and p.returncode != expect_rc:
        raise AssertionError(
            f"CLI exited with {p.returncode} (expected {expect_rc})\n"
            f"cmd: {[bin_path, *args]}\n"
            f"stdout: {p.stdout[:500]}\n"
            f"stderr: {p.stderr[:500]}"
        )
    return p.returncode, p.stdout, p.stderr


def run_dag_json(
    bin_path: str,
    repo_dir: Path,
    extra_args: list[str] | None = None,
    *,
    stdin_data: str | None = None,
    expect_rc: int | None = 0,
) -> dict[str, Any]:
    args = ["graph", str(repo_dir), "--json"] + (extra_args or [])
    _, out, err = run_cli(bin_path, args, stdin_data=stdin_data, expect_rc=expect_rc)
    try:
        report = json.loads(out)
    except json.JSONDecodeError as exc:
        raise AssertionError(
            f"Invalid JSON from `uhdiff {' '.join(args)}`: {exc}\n"
            f"stdout: {out[:500]}\nstderr: {err[:500]}"
        ) from exc
    check_dag_invariants(report, context=f"uhdiff {' '.join(args)}")
    if report.get("companion_types_dag") is not None:
        check_dag_invariants(
            report["companion_types_dag"],
            context=f"companion_types_dag of uhdiff {' '.join(args)}",
        )
    return report


def check_dag_invariants(report: dict[str, Any], *, context: str = "") -> None:
    """Validates the 4 universal DAG invariants on any DagReport."""
    layer_by_id: dict[str, int] = {}
    for n in report.get("nodes", []):
        nid = n.get("id")
        assert isinstance(nid, str) and nid, f"[{context}] node missing id: {n}"
        assert "topo_layer" in n, f"[{context}] node missing topo_layer: {n}"
        assert nid not in layer_by_id, f"[{context}] duplicate node id: {nid}"
        layer_by_id[nid] = int(n["topo_layer"])
    for ext in report.get("external_boundaries", []):
        eid = ext.get("id")
        assert isinstance(eid, str) and eid, (
            f"[{context}] external boundary missing id: {ext}"
        )
        layer_by_id[eid] = int(ext.get("topo_layer", 0))

    for e in report.get("edges", []):
        u, v = e.get("from"), e.get("to")
        assert u in layer_by_id, f"[{context}] edge dangling `from`: {e}"
        assert v in layer_by_id, f"[{context}] edge dangling `to`: {e}"
        assert u != v, f"[{context}] self-loop detected: {e}"
        assert layer_by_id[u] > layer_by_id[v], (
            f"[{context}] topo_layer violation on edge {u} (L{layer_by_id[u]}) "
            f"-> {v} (L{layer_by_id[v]})"
        )


def has_edge(
    report: dict[str, Any],
    from_sub: str,
    to_sub: str,
    *,
    dispatch: str | None = None,
) -> bool:
    for e in report.get("edges", []):
        if from_sub in e.get("from", "") and to_sub in e.get("to", ""):
            if dispatch is None or e.get("dispatch", "").lower() == dispatch.lower():
                return True
    return False


def has_node(report: dict[str, Any], sub: str) -> bool:
    for n in report.get("nodes", []):
        if sub in n.get("id", "") or sub in n.get("qualified_name", ""):
            return True
        for m in n.get("members", []):
            if sub in m:
                return True
    return False


def has_ext(report: dict[str, Any], sub: str, *, kind: str | None = None) -> bool:
    for ext in report.get("external_boundaries", []):
        hay = f"{ext.get('id', '')} {ext.get('origin', '')} {ext.get('target', '')}"
        if sub in hay:
            if kind is None or ext.get("kind", "").lower() == kind.lower():
                return True
    return False


# ---------------------------------------------------------------------------
# Test Cases (grouped by milestone)
# ---------------------------------------------------------------------------


def test_go1_packages_imports_boundaries_and_tests(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/demo\n\ngo 1.22\n",
            "internal/mathx/add.go": (
                "package mathx\n"
                "func Add(a, b int) int { return a + b }\n"
                "func helper(x int) int { return x * 2 }\n"
                "func DoubleAdd(a, b int) int { return helper(Add(a, b)) }\n"
            ),
            "internal/mathx/add_test.go": (
                "package mathx\n"
                'import "testing"\n'
                "func TestAdd(t *testing.T) { _ = Add(1, 2) }\n"
            ),
            "cmd/main.go": (
                "package main\n"
                "import (\n"
                '    "fmt"\n'
                '    mx "example.com/demo/internal/mathx"\n'
                '    "example.com/thirdparty/errors"\n'
                ")\n"
                "func main() {\n"
                "    v := mx.DoubleAdd(1, 2)\n"
                '    fmt.Println(v, errors.New("ok"))\n'
                "}\n"
            ),
        },
    )

    r_all = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "all"])
    assert not r_all["unresolved_internal"], (
        f"unexpected unresolved: {r_all['unresolved_internal']}"
    )
    assert has_edge(r_all, "main.main", "DoubleAdd"), (
        f"missing main -> DoubleAdd: {r_all['edges']}"
    )
    assert has_edge(r_all, "DoubleAdd", "Add"), (
        f"missing DoubleAdd -> Add: {r_all['edges']}"
    )
    assert has_edge(r_all, "DoubleAdd", "helper"), (
        f"missing DoubleAdd -> helper: {r_all['edges']}"
    )
    assert has_ext(r_all, "fmt", kind="stdlib"), (
        f"expected fmt stdlib boundary: {r_all['external_boundaries']}"
    )
    assert has_ext(r_all, "example.com/thirdparty/errors", kind="dependency"), (
        f"expected third-party dependency boundary: {r_all['external_boundaries']}"
    )
    assert has_node(r_all, "TestAdd"), "add_test.go should be included by default"
    test_nodes = [n for n in r_all["nodes"] if "TestAdd" in n.get("id", "")]
    assert test_nodes and test_nodes[0].get("is_test") is True, (
        f"TestAdd node must be tagged is_test=true: {test_nodes}"
    )

    # `--boundaries none` hides external leaves
    r_none = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "none"])
    assert not r_none.get("external_boundaries"), (
        f"--boundaries none must omit external boundaries: {r_none['external_boundaries']}"
    )

    # `--exclude-tests` omits TestAdd
    r_no_tests = run_dag_json(bin_path, tmp, ["--layer", "calls", "--exclude-tests"])
    assert not has_node(r_no_tests, "TestAdd"), "--exclude-tests should exclude TestAdd"


def test_go1_dot_import_stdlib(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/dotimp\n\ngo 1.22\n",
            "main.go": (
                'package main\nimport . "fmt"\nfunc main() { Println("hi") }\n'
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "all"])
    assert not r["unresolved_internal"], (
        f"dot-import stdlib should not be unresolved: {r['unresolved_internal']}"
    )


def test_go2_structs_receivers_chains_and_embedding(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/srv\n\ngo 1.22\n",
            "store/store.go": (
                "package store\n"
                "type Base struct{}\n"
                "func (b *Base) Ping() bool { return true }\n"
                "type Repo struct { *Base }\n"
                "func (r *Repo) Save(k string) error { _ = r.Ping(); return nil }\n"
            ),
            "app/server.go": (
                "package app\n"
                'import "example.com/srv/store"\n'
                "type Server struct { repo *store.Repo }\n"
                "func NewServer(r *store.Repo) *Server { return &Server{repo: r} }\n"
                "func (s *Server) Repo() *store.Repo { return s.repo }\n"
                "func Run(r *store.Repo) error {\n"
                "    srv := NewServer(r)\n"
                "    _ = srv.Repo().Ping()\n"
                '    return NewServer(r).Repo().Save("k")\n'
                "}\n"
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "all"])
    assert not r["unresolved_internal"], (
        f"unexpected unresolved: {r['unresolved_internal']}"
    )
    assert has_edge(r, "Run", "NewServer"), f"missing Run -> NewServer: {r['edges']}"
    assert has_edge(r, "Run", "Repo"), f"missing Run -> Server.Repo: {r['edges']}"
    assert has_edge(r, "Run", "Ping"), (
        f"missing promoted embedded method Ping: {r['edges']}"
    )
    assert has_edge(r, "Run", "Save"), f"missing chained Save call: {r['edges']}"


def test_go3_locals_multireturn_range_closures_and_fntables(
    bin_path: str, tmp: Path
) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/flow\n\ngo 1.22\n",
            "pkg/flow.go": (
                "package pkg\n"
                "type Item struct { ID string }\n"
                "func (it Item) Process() string { return it.ID }\n"
                "func LoadAll() ([]Item, error) { return nil, nil }\n"
                "func onCreate() {}\n"
                "func Run() {\n"
                "    items, err := LoadAll()\n"
                "    if err != nil { return }\n"
                "    for _, it := range items {\n"
                "        _ = it.Process()\n"
                "    }\n"
                '    handlers := map[string]func(){"create": onCreate}\n'
                '    handlers["create"]()\n'
                "}\n"
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "all"])
    assert not r["unresolved_internal"], (
        f"unexpected unresolved: {r['unresolved_internal']}"
    )
    assert has_edge(r, "Run", "LoadAll"), f"missing Run -> LoadAll: {r['edges']}"
    assert has_edge(r, "Run", "Process"), (
        f"missing range elem -> Item.Process: {r['edges']}"
    )
    assert has_edge(r, "Run", "onCreate"), (
        f"missing fn-table dispatch -> onCreate: {r['edges']}"
    )


def test_go4_interfaces_structural_satisfaction_and_signature_precision(
    bin_path: str, tmp: Path
) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/iface\n\ngo 1.22\n",
            "api/runner.go": (
                "package api\n"
                "type Runner interface {\n"
                "    Run(x int) error\n"
                "}\n"
                "func Execute(r Runner) error {\n"
                "    return r.Run(42)\n"
                "}\n"
            ),
            "impl/workers.go": (
                "package impl\n"
                "type FastWorker struct{}\n"
                "func (FastWorker) Run(x int) error { return nil }\n"
                "type SlowWorker struct{}\n"
                "func (SlowWorker) Run(x int) error { return nil }\n"
                "// Wrong signature: takes string instead of int, must NOT satisfy Runner\n"
                "type FakeWorker struct{}\n"
                "func (FakeWorker) Run(s string) error { return nil }\n"
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "all"])
    assert not r["unresolved_internal"], (
        f"unexpected unresolved: {r['unresolved_internal']}"
    )
    # The call names the interface method; each satisfying method is a possible override of it.
    assert has_edge(r, "Execute", "Runner.Run", dispatch="direct"), (
        f"missing call to the interface method Runner.Run: {r['edges']}"
    )
    assert has_edge(r, "Runner.Run", "FastWorker.Run", dispatch="override"), (
        f"missing override edge to FastWorker.Run: {r['edges']}"
    )
    assert has_edge(r, "Runner.Run", "SlowWorker.Run", dispatch="override"), (
        f"missing override edge to SlowWorker.Run: {r['edges']}"
    )
    assert not has_edge(r, "", "FakeWorker.Run"), (
        f"FakeWorker has incompatible Run(string) signature and must NOT be a target: {r['edges']}"
    )


def test_go5_generics_range_var_and_generated_proto_pkg(
    bin_path: str, tmp: Path
) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/genapp\n\ngo 1.22\n",
            "types/types.go": (
                "package types\n"
                "type ClassName struct { Name string }\n"
                "func (c ClassName) FullyQualifiedClassName() string { return c.Name }\n"
            ),
            "sorted_set/set.go": (
                "package sorted_set\n"
                "type SortedSet[T any] struct { items []T }\n"
                "func NewSortedSetFn[T any](in []T) *SortedSet[T] { return &SortedSet[T]{items: in} }\n"
                "func (s *SortedSet[T]) SortedSlice() []T { return s.items }\n"
            ),
            "gen/generate.go": (
                "package gen\n"
                "import (\n"
                '    "example.com/genapp/sorted_set"\n'
                '    "example.com/genapp/types"\n'
                '    pb "example.com/genapp/proto/v1"\n'
                ")\n"
                "func Generate() string {\n"
                "    _ = pb.NewClient()\n"
                "    names := sorted_set.NewSortedSetFn[types.ClassName](nil)\n"
                '    out := ""\n'
                "    for _, cn := range names.SortedSlice() {\n"
                "        out = cn.FullyQualifiedClassName()\n"
                "    }\n"
                "    return out\n"
                "}\n"
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "calls", "--boundaries", "all"])
    assert not r["unresolved_internal"], (
        f"unexpected unresolved: {r['unresolved_internal']}"
    )
    assert has_edge(r, "Generate", "NewSortedSetFn"), (
        f"missing Generate -> NewSortedSetFn: {r['edges']}"
    )
    assert has_edge(r, "Generate", "SortedSlice"), (
        f"missing Generate -> SortedSlice: {r['edges']}"
    )
    assert has_edge(r, "Generate", "FullyQualifiedClassName"), (
        f"generic [types.ClassName] did not propagate to range var: {r['edges']}"
    )
    assert has_ext(r, "proto/v1"), (
        f"in-module generated proto pkg should be ExternalBoundary: {r['external_boundaries']}"
    )


def test_scc_mutual_recursion_condensation(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/scc\n\ngo 1.22\n",
            "main.go": (
                "package main\n"
                "func leaf() {}\n"
                "func ping(n int) { if n > 0 { pong(n-1) } else { leaf() } }\n"
                "func pong(n int) { if n > 0 { ping(n-1) } }\n"
                "func entry() { ping(3) }\n"
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "calls"])
    assert not r["unresolved_internal"], (
        f"unexpected unresolved: {r['unresolved_internal']}"
    )
    groups = [n for n in r["nodes"] if n.get("kind") == "recursive_group"]
    assert len(groups) == 1, (
        f"expected exactly 1 RecursiveGroup for ping<->pong, got: {groups}"
    )
    members = " ".join(groups[0].get("members", []))
    assert "ping" in members and "pong" in members, (
        f"group must contain ping & pong: {groups[0]}"
    )


def test_types_layer_and_both_isolation(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/schema\n\ngo 1.22\n",
            "model/model.go": (
                "package model\n"
                "type Ident interface { ID() string }\n"
                "type Base struct { Key string }\n"
                "type User struct {\n"
                "    Base\n"
                "    Org *Org\n"
                "}\n"
                "func (u User) ID() string { return u.Key }\n"
                "type Org struct { Name string }\n"
                "type UserAlias = User\n"
            ),
        },
    )
    r = run_dag_json(bin_path, tmp, ["--layer", "both"])
    td = r.get("companion_types_dag")
    assert td is not None, "--layer both must populate companion_types_dag"
    assert not td.get("unresolved_internal"), (
        f"unexpected unresolved types: {td.get('unresolved_internal')}"
    )
    assert has_edge(td, "User", "Org", dispatch="struct_field"), (
        f"missing StructField User->Org: {td['edges']}"
    )
    assert has_edge(td, "User", "Base", dispatch="embeds"), (
        f"missing Embeds User->Base: {td['edges']}"
    )
    assert has_edge(td, "User", "Ident", dispatch="implements"), (
        f"missing Implements User->Ident: {td['edges']}"
    )
    assert has_edge(td, "UserAlias", "User", dispatch="type_alias"), (
        f"missing TypeAlias: {td['edges']}"
    )
    # Zero cross-layer leakage: calls DAG must not contain type edges, types DAG must not contain call edges
    call_dispatches = {e.get("dispatch") for e in r.get("edges", [])}
    type_dispatches = {e.get("dispatch") for e in td.get("edges", [])}
    assert call_dispatches.isdisjoint(
        {"struct_field", "embeds", "implements", "type_alias"}
    ), f"type edges leaked into calls DAG: {call_dispatches}"
    assert type_dispatches.isdisjoint(
        {"direct", "dynamic_dispatch", "callback", "bridge"}
    ), f"call edges leaked into types DAG: {type_dispatches}"


def test_diff_mode_bridges_and_historical_commits(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/diffdemo\n\ngo 1.22\n",
            "pkg/chain.go": (
                "package pkg\n"
                "func Leaf() int { return 1 }\n"
                "func Mid() int { return Leaf() + 1 }\n"
                "func Top() int { return Mid() + 1 }\n"
                "func Unrelated() int { return 99 }\n"
            ),
        },
    )
    run_git(tmp, "init", "-b", "main")
    run_git(tmp, "add", ".")
    run_git(tmp, "commit", "-m", "initial")
    sha1 = run_git(tmp, "rev-parse", "HEAD")

    # Edit both Top and Leaf (leaving Mid untouched!) -> `--bridges` must connect Top -> Leaf
    write_repo(
        tmp,
        {
            "pkg/chain.go": (
                "package pkg\n"
                "func Leaf() int { return 2 }\n"
                "func Mid() int { return Leaf() + 1 }\n"
                "func Top() int { return Mid() + 10 }\n"
                "func Unrelated() int { return 99 }\n"
            ),
        },
    )
    run_git(tmp, "add", ".")
    run_git(tmp, "commit", "-m", "edit top and leaf")
    sha2 = run_git(tmp, "rev-parse", "HEAD")

    # Dirty working tree edit to Unrelated (must NOT affect `--base sha1 --head sha2`)
    write_repo(
        tmp,
        {
            "pkg/chain.go": (
                "package pkg\n"
                "func Leaf() int { return 2 }\n"
                "func Mid() int { return Leaf() + 1 }\n"
                "func Top() int { return Mid() + 10 }\n"
                "func Unrelated() int { return 999 }\n"
            ),
        },
    )

    r = run_dag_json(bin_path, tmp, ["--base", sha1, "--head", sha2, "--bridges"])
    assert has_node(r, "Top") and has_node(r, "Leaf"), (
        f"changed nodes missing: {r['nodes']}"
    )
    assert has_edge(r, "Top", "Leaf", dispatch="bridge"), (
        f"expected Bridge edge Top -> Leaf across unchanged Mid: {r['edges']}"
    )
    # Unrelated was only edited in dirty working tree, not between sha1..sha2
    unrelated_changed = any(
        "Unrelated" in n.get("id", "") and n.get("changed") for n in r["nodes"]
    )
    assert not unrelated_changed, (
        "dirty working tree leaked into historical --base..--head diff"
    )

    # Also test `--diff -` via stdin
    patch = run_git(tmp, "diff", sha1, sha2)
    r_stdin = run_dag_json(
        bin_path, tmp, ["--diff", "-", "--bridges"], stdin_data=patch + "\n"
    )
    assert has_edge(r_stdin, "Top", "Leaf", dispatch="bridge"), (
        f"--diff - stdin failed to synthesize Bridge edge: {r_stdin['edges']}"
    )


def test_strict_mode_and_error_resilience(bin_path: str, tmp: Path) -> None:
    write_repo(
        tmp,
        {
            "go.mod": "module example.com/strict\n\ngo 1.22\n",
            "main.go": "package main\nfunc main() { missingFn() }\n",
        },
    )
    # Non-strict returns 0 with unresolved_internal populated
    r = run_dag_json(bin_path, tmp, ["--layer", "calls"], expect_rc=0)
    assert len(r["unresolved_internal"]) >= 1, (
        "expected missingFn in unresolved_internal"
    )

    # `--strict` returns non-zero
    rc, _, _ = run_cli(
        bin_path, ["graph", str(tmp), "--strict", "--json"], expect_rc=None
    )
    assert rc != 0, "--strict must exit non-zero when unresolved_internal is non-empty"

    # Syntax-error resilience: broken Go file must not crash the binary
    write_repo(tmp, {"broken.go": "package main\nfunc broken( {{{{{ \n"})
    run_dag_json(bin_path, tmp, ["--layer", "calls"], expect_rc=0)


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------

TESTS: list[tuple[str, str, Any]] = [
    (
        "go-1",
        "go1_packages_imports_boundaries_and_tests",
        test_go1_packages_imports_boundaries_and_tests,
    ),
    ("go-1", "go1_dot_import_stdlib", test_go1_dot_import_stdlib),
    (
        "go-2",
        "go2_structs_receivers_chains_and_embedding",
        test_go2_structs_receivers_chains_and_embedding,
    ),
    (
        "go-3",
        "go3_locals_multireturn_range_closures_and_fntables",
        test_go3_locals_multireturn_range_closures_and_fntables,
    ),
    (
        "go-4",
        "go4_interfaces_structural_satisfaction_and_signature_precision",
        test_go4_interfaces_structural_satisfaction_and_signature_precision,
    ),
    (
        "go-5",
        "go5_generics_range_var_and_generated_proto_pkg",
        test_go5_generics_range_var_and_generated_proto_pkg,
    ),
    (
        "core",
        "scc_mutual_recursion_condensation",
        test_scc_mutual_recursion_condensation,
    ),
    ("types", "types_layer_and_both_isolation", test_types_layer_and_both_isolation),
    (
        "diff",
        "diff_mode_bridges_and_historical_commits",
        test_diff_mode_bridges_and_historical_commits,
    ),
    ("core", "strict_mode_and_error_resilience", test_strict_mode_and_error_resilience),
]


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Functional boundary test suite for uhdiff"
    )
    parser.add_argument(
        "--bin",
        default=str(
            Path(__file__).resolve().parent.parent / "target" / "debug" / "uhdiff"
        ),
        help="Path to compiled uhdiff binary",
    )
    parser.add_argument(
        "--milestone",
        default="all",
        choices=[
            "all",
            "core",
            "go-1",
            "go-2",
            "go-3",
            "go-4",
            "go-5",
            "types",
            "diff",
        ],
        help="Run only tests for a specific milestone",
    )
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()

    if not Path(args.bin).is_file():
        print(
            f"ERROR: binary not found at {args.bin}. Run `cargo build` first.",
            file=sys.stderr,
        )
        return 2

    selected = [t for t in TESTS if args.milestone == "all" or t[0] == args.milestone]
    passed = 0
    failed = 0

    for milestone, name, fn in selected:
        tmp = Path(tempfile.mkdtemp(prefix=f"uhdiff_{name}_"))
        try:
            fn(args.bin, tmp)
            print(f"  PASS  [{milestone:<5}] {name}")
            passed += 1
        except Exception as exc:
            print(f"  FAIL  [{milestone:<5}] {name}: {exc}")
            if args.verbose:
                traceback.print_exc()
            failed += 1
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    print(f"\nSummary: {passed} passed, {failed} failed ({len(selected)} total)")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
