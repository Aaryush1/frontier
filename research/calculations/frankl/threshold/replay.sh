#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

copy_module() {
    local name=$1 sha=$2 source=$3 sibling=$4
    if [[ -z "$source" ]]; then
        for dir in "$here/../release-$sibling" "$here/../$sibling" "$here"; do
            if [[ -f "$dir/$name.lean" ]]; then source="$dir/$name.lean"; break; fi
        done
    fi
    if [[ -d "$source" ]]; then source="$source/$name.lean"; fi
    if [[ ! -f "$source" ]]; then
        echo "Missing $name.lean, see README.md for setup" >&2
        exit 1
    fi
    if [[ "$(sha256sum "$source" | cut -d' ' -f1)" != "$sha" ]]; then
        echo "Unexpected $name.lean digest" >&2
        exit 1
    fi
    cp "$source" "$tmp/$name.lean"
}
copy_module FranklDimension fd7ed887edfff38836794a544dd263170d8589e1a5db6c70a30837b2bd15a09e "${FRANKL_DIMENSION:-}" dimension
copy_module PriceEntropy 2b4dc0d922dc48f33d3879edbcbc58196528fd7b83280e765cccdb8d685adfba "${FRANKL_SEVEN:-}" seven
copy_module FranklSeven 53d0f06460fef12530842a457a7a60a95488a3b39de9a637a21642c781bbecab "${FRANKL_SEVEN:-}" seven
cp "$here/FranklThreshold.lean" "$tmp/FranklThreshold.lean"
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
for name in FranklDimension PriceEntropy FranklSeven FranklThreshold; do
    "${runner[@]}" lake env bash -c '
        export LEAN_PATH="$1:${LEAN_PATH:-}"
        lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
           --root="$1" -o "$1/$2.olean" -j2 -M 9000 "$1/$2.lean"
    ' bash "$tmp" "$name" | tee "$tmp/$name.log"
    python3 "$here/audit.py" "$tmp/$name.log" "$tmp/$name.lean"
done
