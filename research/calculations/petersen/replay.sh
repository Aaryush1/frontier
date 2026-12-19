#!/usr/bin/env bash
# Rebuild all graph6 inputs, boundary profiles and triples in an isolated directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
echo "Calculation directory $work"
cd "$work"
export PYTHONDONTWRITEBYTECODE=1
mkdir wide
geng=${GENG:-nauty-geng}
cxx=${CXX:-g++}
"$cxx" -std=c++20 -O3 -march=native "$src/allpoles.cpp" -o allpoles
"$cxx" -std=c++20 -O3 -march=native "$src/wide-search.cpp" -o wide-search
for n in 3 5 7 9 11 13 15 17;do
  e=$(((3*n-5)/2))
  "$geng" -ct -d1 -D3 "$n" "$e:$e" >"poles$n.g6"
done
wc -l poles*.g6
cat poles{3,5,7,9,11,13,15,17}.g6 | (cd wide && ../allpoles 2>all.log)
python3 "$src/verify_wide.py" >wide/bridges.log
(cd wide && ../wide-search >solutions.txt 2>search.log)
file="$src/../../attempts/petersencoloringconjecture.petersen-coloring-conjecture/20261219-aaryush1-164e00/solution.lean"
python3 "$src/verify_hits.py" "$file" wide/solutions.txt >wide/matches.log
for f in all.log bridges.log search.log solutions.txt matches.log;do
  diff -u "$src/expected/$f" "wide/$f"
done
sha256sum --quiet -c "$src/expected/generated.sha256"
echo "All recorded outputs reproduced."
