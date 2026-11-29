#!/usr/bin/env python3
"""
Performance & memory profiling benchmark suite for `uhdiff`.

Generates scalable synthetic Go stress repositories (Small / Medium / Large)
and optionally benchmarks user-supplied repositories via `--repo`. Reports
min/median/p95 wall-clock latency, throughput (files/sec, callables/sec),
peak RSS, and Bonus Performance Tier.

Usage:
    cargo build --release
    python3 scripts/bench_profile.py --runs 5
    python3 scripts/bench_profile.py --runs 5 --profile-stages
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def generate_synthetic_go_repo(
    root: Path, *, num_packages: int, files_per_pkg: int
) -> None:
    """Generates a realistic multi-package Go repo with structs, interfaces, generics, and chains."""
    (root / "go.mod").write_text(
        "module example.com/bench\n\ngo 1.22\n", encoding="utf-8"
    )

    # Shared generic container + interface package
    core_dir = root / "pkg" / "core"
    core_dir.mkdir(parents=True, exist_ok=True)
    (core_dir / "core.go").write_text(
        "package core\n"
        "type Processor interface { Process(id int) int }\n"
        "type Box[T any] struct { Items []T }\n"
        "func NewBox[T any](items []T) *Box[T] { return &Box[T]{Items: items} }\n"
        "func (b *Box[T]) All() []T { return b.Items }\n",
        encoding="utf-8",
    )

    for p in range(num_packages):
        pkg_name = f"svc{p}"
        pkg_dir = root / "pkg" / pkg_name
        pkg_dir.mkdir(parents=True, exist_ok=True)
        prev_import = f'    prev "example.com/bench/pkg/svc{p - 1}"\n' if p > 0 else ""
        for f in range(files_per_pkg):
            struct_name = f"Worker{f}"
            lines = [
                f"package {pkg_name}",
                "import (",
                '    "fmt"',
                '    "example.com/bench/pkg/core"',
                prev_import.rstrip("\n") if prev_import else "",
                ")",
                f"type {struct_name} struct {{ ID int }}",
                f"func New{struct_name}(id int) *{struct_name} {{ return &{struct_name}{{ID: id}} }}",
                f"func (w *{struct_name}) Process(id int) int {{ return w.ID + id }}",
                f"func (w *{struct_name}) StepA(x int) int {{ return w.Process(x) + 1 }}",
                f"func (w *{struct_name}) StepB(x int) int {{ return w.StepA(x) + 2 }}",
                f"func Run{f}(p core.Processor) int {{",
                f"    w := New{struct_name}({f})",
                f"    box := core.NewBox[*{struct_name}]([]*{struct_name}{{w}})",
                "    total := p.Process(w.StepB(1))",
                "    for _, item := range box.All() {",
                "        total += item.StepA(total)",
                "    }",
                "    fmt.Println(total)",
                "    return total",
                "}",
            ]
            if p > 0 and f == 0:
                lines.append(
                    f"func CrossPkg{p}() int {{ return prev.Run0(New{struct_name}(0)) }}"
                )
            (pkg_dir / f"worker_{f}.go").write_text(
                "\n".join(l for l in lines if l != "") + "\n",
                encoding="utf-8",
            )


def measure_once(
    bin_path: str,
    repo_dir: Path,
    extra_args: list[str],
    *,
    profile_stages: bool,
) -> tuple[float, int, dict, str]:
    env = os.environ.copy()
    if profile_stages:
        env["UHDIFF_PROFILE"] = "1"

    cmd = [bin_path, "graph", str(repo_dir), "--json", *extra_args]
    is_macos = platform.system() == "Darwin"
    wrapped = ["/usr/bin/time", "-l", *cmd] if is_macos else cmd

    t0 = time.perf_counter()
    p = subprocess.run(wrapped, env=env, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if p.returncode != 0:
        raise RuntimeError(f"Benchmark failed (rc={p.returncode}): {p.stderr[:400]}")

    rss_bytes = 0
    if is_macos:
        m = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
        if m:
            rss_bytes = int(m.group(1))

    profile_line = ""
    for line in p.stderr.splitlines():
        if "profile" in line.lower():
            profile_line = line.strip()

    data = json.loads(p.stdout)
    return dt_ms, rss_bytes, data, profile_line


def tier_label(name: str, median_ms: float) -> str:
    if name == "synth-large":
        if median_ms < 120:
            return "PLATINUM"
        if median_ms < 180:
            return "GOLD"
        if median_ms < 300:
            return "SILVER"
        if median_ms < 600:
            return "BRONZE"
        return "BASELINE"
    return "-"


def bench_target(
    bin_path: str,
    name: str,
    repo_dir: Path,
    extra_args: list[str],
    runs: int,
    profile_stages: bool,
) -> None:
    # 1 warmup run (OS page cache)
    _, _, data, _ = measure_once(bin_path, repo_dir, extra_args, profile_stages=False)

    times: list[float] = []
    rss_max = 0
    last_profile = ""
    for _ in range(runs):
        dt, rss, data, prof = measure_once(
            bin_path, repo_dir, extra_args, profile_stages=profile_stages
        )
        times.append(dt)
        rss_max = max(rss_max, rss)
        if prof:
            last_profile = prof

    times.sort()
    med = statistics.median(times)
    p95 = times[min(len(times) - 1, int(len(times) * 0.95))]
    stats = data.get("stats", {})
    files = stats.get("files_indexed", stats.get("parsed_files", 0))
    callables = stats.get("callables", stats.get("callables_total", 0))
    unres = len(data.get("unresolved_internal", []))
    fps = (files / (med / 1000.0)) if med > 0 else 0.0
    rss_mb = rss_max / (1024 * 1024) if rss_max else 0.0
    tier = tier_label(name, med)

    print(
        f"{name:<14} {times[0]:>7.1f}ms {med:>7.1f}ms {p95:>7.1f}ms "
        f"{files:>6} {callables:>7} {fps:>7.0f}/s {rss_mb:>6.1f}MB {unres:>6}  {tier}"
    )
    if profile_stages and last_profile:
        print(f"   -> {last_profile}")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Performance & RSS profiling suite for uhdiff"
    )
    parser.add_argument(
        "--bin",
        default=str(
            Path(__file__).resolve().parent.parent / "target" / "release" / "uhdiff"
        ),
        help="Path to compiled uhdiff binary (recommend ReleaseFast)",
    )
    parser.add_argument("--runs", type=int, default=5, help="Timed runs per benchmark")
    parser.add_argument(
        "--layer", default="both", choices=["calls", "types", "files", "both"]
    )
    parser.add_argument(
        "--profile-stages",
        action="store_true",
        help="Print UHDIFF_PROFILE=1 stage line",
    )
    parser.add_argument(
        "--skip-large", action="store_true", help="Skip 1,000-file synthetic repo"
    )
    parser.add_argument(
        "--repo",
        action="append",
        default=[],
        help="Optional local repository path to benchmark (repeatable)",
    )
    args = parser.parse_args()

    if not Path(args.bin).is_file():
        print(
            f"ERROR: binary not found at {args.bin}. Run `cargo build --release` first.",
            file=sys.stderr,
        )
        return 2

    print(
        f"{'Target':<14} {'Min':>9} {'Median':>9} {'P95':>9} "
        f"{'Files':>6} {'Funcs':>7} {'Files/s':>9} {'PeakRSS':>8} {'Unres':>6}  Tier"
    )
    print("-" * 96)

    tmp_root = Path(tempfile.mkdtemp(prefix="uhdiff_bench_"))
    try:
        suites = [
            ("synth-small", 10, 5),  # ~51 files
            ("synth-med", 30, 10),  # ~301 files
        ]
        if not args.skip_large:
            suites.append(("synth-large", 50, 20))  # ~1,001 files

        for name, npkgs, fpp in suites:
            d = tmp_root / name
            d.mkdir()
            generate_synthetic_go_repo(d, num_packages=npkgs, files_per_pkg=fpp)
            bench_target(
                args.bin,
                name,
                d,
                ["--layer", args.layer],
                args.runs,
                args.profile_stages,
            )

        for raw_path in args.repo:
            rpath = Path(raw_path)
            if rpath.is_dir():
                bench_target(
                    args.bin,
                    rpath.name,
                    rpath,
                    ["--layer", args.layer],
                    args.runs,
                    args.profile_stages,
                )
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
