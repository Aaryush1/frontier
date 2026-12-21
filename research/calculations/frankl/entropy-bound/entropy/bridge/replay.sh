#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
structure="${FRANKL_STRUCTURE:-$here/../../structure}"
export PATH="$HOME/.elan/bin:$PATH"
cd "${FRONTIER_LEAN:-/workspace/frontier/lean}"
build="${MASK_BUILD:-$here/build}"
mkdir -p "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
run_module() {
  local root=$1 name=$2
  local -a runner=()
  if [[ -x /workspace/scratch/frontier-parallel/lean-job ]]; then
    runner=(/workspace/scratch/frontier-parallel/lean-job)
  fi
  echo "Checking $name.lean"
  "${runner[@]}" lake env lean -j1 -M 8000 --root="$root" -o "$build/$name.olean" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false "$root/$name.lean"
}
run_module "$structure" Base
run_module "$structure" Peeling
for name in MaskBound MaskRows MaskTransport MaskWeights MaskGrowth MaskArithmetic MaskCanonical \
            MaskRatios MaskStrong MaskDecimal MaskThresholds; do
  run_module "$here" "$name"
done
