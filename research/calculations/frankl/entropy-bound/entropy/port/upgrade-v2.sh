#!/usr/bin/env bash
# Optional fast path after a successful full v2, v3, v4 or v5 replay in a separate directory.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
v2="$(cd -- "${1:?Pass the old v2, v3, v4 or v5 entropy/port directory}" && pwd)"
cd "$here"
if [[ "$v2" == "$here" || -e "$here/build" || -e "$here/adapted" ]]; then
    echo "Use a fresh v6 checkout and pass the separate completed v2, v3, v4 or v5 port directory" >&2
    exit 2
fi
(cd "$v2" && python3 audit.py >/dev/null)
if [[ ! -e upstream ]]; then
    ln -s "$v2/upstream" upstream
fi
python3 verify-upstream.py
python3 prepare.py
python3 prepare-tight.py
python3 prepare-point.py
python3 prepare-two.py
python3 prepare-output.py
python3 split-pairs.py
for file in "$v2"/adapted/*.lean; do
    cmp "$file" "adapted/$(basename -- "$file")"
done
for file in "$v2"/*.lean; do
    if [[ "$(basename -- "$file")" != PointPost.lean || -e "$v2/TwoFinite.lean" ]]; then
        cmp "$file" "$(basename -- "$file")"
    fi
done
for file in "$v2"/../bridge/*.lean "$v2"/../../structure/*.lean; do
    cmp "$file" "$here/${file#"$v2/"}"
done
cp -a "$v2/build/." build/
cp -a "$v2/logs/." logs/
if [[ ! -e "$v2/TwoFinite.lean" ]]; then
for name in PointPost PointArithmetic PointCover PointFinite PointThresholds \
            TwoCost TwoPost TwoArithmetic TwoSelection TwoCover TwoFinite TwoThresholds; do
    bash ./build-one "$name"
done
fi
if [[ ! -e "$v2/ClipFinite.lean" ]]; then
for name in Perturb PerturbWinner Output OutputCover Clipping ClipScalar ClipFinite ClipThresholds ClipRate; do
    bash ./build-one "$name"
done
fi
if [[ ! -e "$v2/DeleteFrequency.lean" ]]; then
for name in Thin Balance DeleteBound DeleteTests DeleteFrequency DeleteThresholds; do
    bash ./build-one "$name"
done
fi
for name in \
            Maximum Hellinger Reflection OptimalBound RationalLoss Contraction \
            ActiveMargin MarginBound MarginTests MarginLarge MarginSmall MarginRate; do
    bash ./build-one "$name"
done
python3 audit.py
