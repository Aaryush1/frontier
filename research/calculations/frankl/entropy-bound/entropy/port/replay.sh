#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
cd "$here"
export PATH="$HOME/.elan/bin:$PATH"
bash ./fetch-upstream.sh
python3 prepare.py
python3 prepare-tight.py
python3 prepare-point.py
python3 prepare-two.py
python3 prepare-output.py
python3 split-pairs.py
python3 check_certificate.py | tee logs/check_certificate.log
case "${1:-all}" in
  --arithmetic-only) exit 0 ;;
  all|--frequency-only) ;;
  *) echo "Usage: $0 [--arithmetic-only|--frequency-only]" >&2; exit 2 ;;
esac
export FRONTIER_LEAN="${FRONTIER_LEAN:-/workspace/frontier/lean}"
if [[ "$(cat "$FRONTIER_LEAN/lean-toolchain")" != leanprover/lean4:v4.33.1 ]]; then
    echo "Expected Frontier Lean 4.33.1" >&2
    exit 1
fi
for name in FranklEntropy RationalLogCert YangZhangLemma3 YangZhangLemma4 YangZhangCore \
            YZSmall YZCertCheck YZBandSound YangZhangReduction YZCertificateData; do
    bash ./build-one "$name"
done
for i in {01..12}; do
    if [[ $i == 04 || $i == 05 || $i == 06 ]]; then
        bash ./build-one "YZPairs${i}Block"
    fi
    bash ./build-one "YZPairs$i"
    bash ./build-one "YZCorners$i"
done
for name in YZCertificate4005 Improved FrontierForm Dilution PointCost PointPost PointCover \
            PointLoss PointArithmetic PointFinite PointThresholds \
            TwoCost TwoPost TwoArithmetic TwoSelection TwoCover TwoFinite TwoThresholds \
            Perturb PerturbWinner Output OutputCover Clipping ClipScalar ClipFinite ClipThresholds ClipRate \
            Thin Balance DeleteBound DeleteTests DeleteFrequency DeleteThresholds \
            Maximum Hellinger Reflection OptimalBound RationalLoss Contraction \
            ActiveMargin MarginBound MarginTests MarginLarge MarginSmall MarginRate; do
    bash ./build-one "$name"
done
if [[ "${1:-all}" != --frequency-only ]]; then
    MASK_BUILD="$here/build" bash ../bridge/replay.sh
    for name in MaskCost MaskPost CoverMask MaskResult TightPost TightBound TightTransport \
                TightGrowth TightStrong TightDecimal TightThresholds TightCover DensityResult; do
        bash ./build-one "$name"
    done
fi
python3 audit.py "${1:-all}"
