#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "${FRONTIER_LEAN:-/workspace/frontier/lean}"
export PATH="$HOME/.elan/bin:$PATH"
if [[ "$(cat lean-toolchain)" != leanprover/lean4:v4.33.1 ]]; then
    echo "Expected Lean 4.33.1" >&2
    exit 1
fi
runner=()
if [[ -x /workspace/scratch/frontier-parallel/lean-job ]]; then
    runner=(/workspace/scratch/frontier-parallel/lean-job)
fi
"${runner[@]}" lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    --root="$here" -o "$tmp/FranklDimension.olean" -j2 -M 9000 -DwarningAsError=true \
    "$here/FranklDimension.lean" | tee "$tmp/check.log"
python3 "$here/audit.py" "$tmp/check.log"
