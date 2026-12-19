# Schur 7 direct recoloring, December 19

The starting point is Amaru’s published 1–1778 partition from Frontier PR 225, copied by the parent into `../base.json`. This track requires at least 1779. The local repository's older record of 1696 does not qualify as an improvement here.

No new valid witness. In these filenames P denotes N+1. The seed `pal1780.json` has exactly two bad triples. The unchanged Frontier diagnostic in `diagnose.json` returned `valid=false`, `value=1779`, `omitted=0` and flagged 537 + 537 = 1074 and 537 + 706 = 1243, both in color 6. The same obstruction persists at N = 1780, 1781, 1782, 1784, 1785 with 706 replaced by P−1074. `audit.py` independently recounts each unordered bad triple over ordinary positive integers, including equal summands. No JSON from this directory is a verified improvement.

## Reproduce the near witness

Run from this directory with Python 3 and a C++20 compiler.

```sh
g++ -O3 -march=native -std=c++20 walk.cpp -o walk
for p in 1779 1780 1781 1782 1783 1784 1785 1786
do
  ./walk "$p" 300 50 1400 > "pal$p.log"
done
export PATH=/tmp/bun/bin:$PATH
here=$(pwd)
(cd ../../../../ && bun frontier diagnose "$here/pal1780.json" --problem witness.schur-7 --json) >diagnose.json
python3 audit.py >audit.log
```

The palindromic tabu walk updates ordered modular sum counts under swaps. At multiples of 3 it gives the two positions P/3 and 2P/3 different colors. The internal score weights signed triples and need not equal the number of ordinary violations. `asym.cpp` instead updates ordinary sums and differences independently for all positions.

## Negative search results

Install `python-sat==1.9.dev27` into a local directory `lib` if it is absent and use `export PYTHONPATH=lib`. Each Python experiment is standalone after the preceding seeds and writes its progress to stdout. All SAT logs distinguish UNSAT (`False` or immediate `unsat(up)`) from budget exhaustion (`None`).

* `costbound.py` and `costcheck.py T` examine every recoloring of `pal1780.json` where changing an individual position alone to its proposed color would yield at most T incident bad triples. The original color is always permitted. This restriction leaves the number of simultaneous changes unrestricted and uses no center, palette or symmetry assumptions. CaDiCaL uses exactly one variable per permitted color and position with at-most-one clauses and domain propagation. The independent MiniSat 2.2 encoding uses direct counts and no at-most-one clauses. Any satisfying assignment can be thinned to one label per position. These are computational exclusions of local neighborhoods only.
* `bash lockrun.sh` forces the obstruction's folded positions individually to alternate colors. `bash asymrun.sh` tests six nonreflective variants on all seven near seeds. In particular, forcing position 706 to color 5 in the palindromic case typically moves the difficulty to 161 + 188 = 349 and 188 + 188 = 376 in color 5.
* `sym.py`, `survey.py`, `palette.py`, and `group188.py` test fixed palindromic prefixes, static-cost domains, two- or three-color palette changes plus flexible labels, and grouped changes at lower positions sharing a seed color and the residue pair x and 161−x modulo 188. Some larger trials exhausted their budgets.
* `satord.py`, `satfrag.py`, `satleft.py`, and `satcore.py` explore ordinary, nonreflective repairs while requiring the center to have color 6. The 650,000-conflict run holding only the Amaru prefix of length 536 exhausted its budget.
* `python3 shifts.py` moves the repeated blocks of width 188 to adjacent widths. Then `python3 forceanchors.py` fixes exceptional residues and tests specific forced colors. The width 190 family reaches five ordinary violations, including 161 + 190 = 351 and 190 + 190 = 380.
* `s5walk.cpp`, `s5rigid.cpp`, and `s5wide.cpp` are three further portfolios using Exoo’s five-color certificate in `../template/5-lower-160.txt` and all 66 unit multipliers modulo 161 up to sign. Compile each using the same C++ flags as above and run without arguments. The last two lock 161 and its paired residue, with the wide variant broadening the lower-color support.

The next useful search would move multiple high-conflict labels together, especially the rigid 188/349 positions. Adding more low-cost edits alone cannot sidestep the SAT exclusions.

## Minimal archive and replay

Retain the parent’s `base.json` one directory up. In this directory keep this README, `walk.cpp`, `inspectbase.py`, `audit.py`, `sym.py`, `satord.py`, `costbound.py`, `costcheck.py`, `pal1780.json`, `diagnose.json`, `audit.log`, and the cost logs. The first command block reconstructs every palindromic seed used by the audit. If the Frontier repository or Bun is elsewhere, adjust those two executable paths or use the saved diagnostic.

```sh
python3 -m pip install --target ./lib python-sat==1.9.dev27
export PYTHONPATH=lib
python3 -u costbound.py >costbound.log
for t in 30 39 42
do
  python3 -u costcheck.py "$t" >"costcheck$t.log"
done
```

CaDiCaL excluded T = 27, 30, 33, 36 and 39. It exhausted the 14,000-conflict budget at T = 42. The independent MiniSat 2.2 encoding returned UNSAT at T = 30, 39, and 42 in 100, 2,463, and 20,205 conflicts respectively. Thus according to these SAT runs every solution on 1–1779 has at least one changed position whose proposed color, used at that position alone in the seed, creates 43 or more incident bad triples. This is solver evidence only. No independently checked proof certificate was generated.

The optional transformed S5 runs need the three corresponding C++ files and `../template/5-lower-160.txt`. Their 1,584 + 2,376 + 2,376 parameter trials found no valid extension.

```sh
for name in s5walk s5rigid s5wide
do
  g++ -O3 -march=native -std=c++20 "$name.cpp" -o "$name"
  "./$name" >"$name.log"
done
```

The other experiments described above are exploratory extras in the full scratch directory. `bash controlrun.sh` additionally tests the template team's different length-1778 control at `../template/found1778.json`. This also failed to improve the record in 13 periods.
