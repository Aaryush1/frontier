#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
sourceFile="${FRANKL_DIMENSION:-}"
if [[ -z "$sourceFile" ]]; then
    for d in "$here/../release-dimension" "$here/../dimension" "$here"; do
        if [[ -f "$d/FranklDimension.lean" ]]; then
            sourceFile="$d/FranklDimension.lean"
            break
        fi
    done
fi
if [[ -d "$sourceFile" ]]; then
    sourceFile="$sourceFile/FranklDimension.lean"
fi
if [[ ! -f "$sourceFile" ]]; then
    echo "Set FRANKL_DIMENSION to the accompanying FranklDimension.lean source" >&2
    exit 1
fi
sourceFile="$(realpath "$sourceFile")"
expected=fd7ed887edfff38836794a544dd263170d8589e1a5db6c70a30837b2bd15a09e
if [[ "$(sha256sum "$sourceFile" | cut -d' ' -f1)" != "$expected" ]]; then
    echo "Unexpected FranklDimension.lean digest" >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$sourceFile" "$tmp/FranklDimension.lean"
cp "$here/PriceEntropy.lean" "$here/FranklSeven.lean" "$tmp"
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
for name in FranklDimension PriceEntropy FranklSeven; do
    "${runner[@]}" lake env bash -c '
        export LEAN_PATH="$1:${LEAN_PATH:-}"
        lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
           --root="$1" -o "$1/$2.olean" -j2 -M 9000 "$1/$2.lean"
    ' bash "$tmp" "$name" | tee "$tmp/$name.log"
    python3 "$here/audit.py" "$tmp/$name.log" "$tmp/$name.lean"
done
