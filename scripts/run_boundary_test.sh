#!/usr/bin/env bash
set -euo pipefail
exec python3 "$BOUNDARY_SCRIPT" --bin "$UHDIFF_BIN" --milestone all
