#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
sourceFile="${FRANKL_DESCENT:-}"
if [[ -z "$sourceFile" ]]; then
    for d in "$here/../release-descent" "$here/../descent" "$here"; do
        if [[ -f "$d/FranklDescent.lean" ]]; then
            sourceFile="$d/FranklDescent.lean"
            break
        fi
    done
fi
if [[ -d "$sourceFile" ]]; then
    sourceFile="$sourceFile/FranklDescent.lean"
fi
if [[ ! -f "$sourceFile" ]]; then
    echo "Set FRANKL_DESCENT to the accompanying FranklDescent.lean source" >&2
    exit 1
fi
sourceFile="$(realpath "$sourceFile")"
expected=05a44ff269aa4c18bad7c5efe171fc73532867360b84343d66c57b2e3f363c37
if [[ "$(sha256sum "$sourceFile" | cut -d' ' -f1)" != "$expected" ]]; then
    echo "Unexpected FranklDescent.lean digest" >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$sourceFile" "$tmp/FranklDescent.lean"
cp "$here/FranklStar.lean" "$tmp/FranklStar.lean"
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
for name in FranklDescent FranklStar; do
    "${runner[@]}" lake env bash -c '
        export LEAN_PATH="$1:${LEAN_PATH:-}"
        lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
           --root="$1" -o "$1/$2.olean" -j2 -M 9000 "$1/$2.lean"
    ' bash "$tmp" "$name" | tee "$tmp/$name.log"
    python3 "$here/audit.py" "$tmp/$name.log" "$tmp/$name.lean"
done
