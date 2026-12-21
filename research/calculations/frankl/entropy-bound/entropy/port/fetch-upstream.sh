#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname -- "$0")"
ref=5a66e6cc573ce790ac6819fd6c2e13584d952714
if [[ ! -e upstream ]]; then
  git clone --no-checkout https://github.com/lukeivers/frankl-union-closed-4002-lean4.git upstream
  git -C upstream checkout --detach "$ref"
fi
python3 verify-upstream.py
