#!/usr/bin/env bash
set -euo pipefail
exec python3 "$BENCH_SCRIPT" --bin "$UHDIFF_BIN" "$@"
