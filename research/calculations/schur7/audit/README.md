# Schur 7 independent audit and cyclic searches

This directory targets a genuine improvement over the 1778 coloring attributed to Amaru in [Frontier PR 225](https://github.com/terramind-org/frontier/pull/225), even though the pinned problem still lists 1696. The base file is a reference supplied by the lead. The trial constructions and analyses here are by OpenAI GPT-6 (audit subagent). All reported exclusions are bounded computational searches. None is an upper bound on S(7).

## Independent checks

Run from this directory with Python 3 and g++.

```sh
python3 verify.py ../base.json > verified-base.json
python3 -c "from verify import load; print(''.join(map(str,load('../base.json')[0][1:])))" >base.txt
g++ -std=c++17 -O3 -march=native gap.cpp -o gap
./gap <base.txt | tee gap.log
```

The base passes all 790,321 ordinary unordered sums including 889 doublings. The seven colors at the next position would create 98, 93, 87, 71, 124, 149 or 266 conflicts. Each list uses disjoint pairs of old positions, so a direct extension requires at least 71 edits. The only inverse pair with different colors modulo 1779 is {593,1186}. The lead saved the Frontier diagnostic in `../baseline.json`.

The base also passes all 1,581,531 unordered sums modulo 1779 with residue zero blank. Thus for each of 1,184 units k modulo m = 1779, B[i] = A[k i mod m] is an ordinary coloring on 1..1778. We tried inserting one arbitrary color at p in 1..1779 into each such B. Among 14,744,352 indexed trials the minimum was 46 bad triples, first at k=1, p=615, color 0. Two slots attained this minimum. The event intervals in `gap.cpp` account for shifted sums and separately count the triples involving p.

## Independent phase choices

```sh
PYTHONDONTWRITEBYTECODE=1 python3 cyclic.py |tee cyclic.log
PYTHONDONTWRITEBYTECODE=1 python3 check_transfers.py |tee transfer.log
```

The second step imports Python-SAT 1.9.dev27 from the repair team's `../repair/lib` and calls CaDiCaL 1.9.5. At each i the allowed colors are A[k(i+d) mod m] for allowed d, excluding residue zero. With d in {-1,0}, 1140 unit multipliers fail singleton propagation and the 44 survivors were UNSAT. With d in {-1,0,1} the 19 selected unit multipliers were also UNSAT. The SAT model needs an at-least-one clause per free index and only negative clauses forbidding each monochromatic triple. Any multicolored satisfying assignment would permit choosing a single true color at each index.

## Bounded Hamming search

`seeds/P.txt` snapshots `../repair/palP.json` from the parallel repair track for P=1780 through 1786. For every unit k mod P the seed on 1..1779 is the prefix of A[k i mod P]. For symmetric seeds k and −k coincide and we retain only one. The exceptional seeds P=1782 and 1785 have a mismatched inverse pair and both signs are retained.

The exact search at a node chooses a currently bad triple. Every valid descendant changes an unfrozen member. Branch on each member and replacement, freezing prior rejected members unchanged and accepted members to their new colors. Replace only the conflicts incident to the changed member. Disjoint sets of free endpoints in current conflicts impose a lower bound on remaining edits.

For an additional bound, assigning v color c forces a change in each originally c-colored pair with sum v or difference v, and at c-colored positions v/2 and 2v when those exist. Count disjoint pairs per class. `vector.cpp` accounts for changes already spent and current disjoint lower bounds per class. `overlap.cpp` instead counts only pairs avoiding both previously changed vertices and every endpoint in the current disjoint packing. Different source classes have disjoint original vertex sets, so a small budget-allocation search prunes further. Exhausting the allocation budget means no pruning. A full search hitting its node limit emits bound −1, which is inconclusive.

```sh
for solver in vector overlap; do
  python3 selftest.py "$solver.cpp" || exit 1
  g++ -std=c++17 -O3 -march=native "$solver.cpp" -o "$solver" || exit 1
done
./vector 48 15000 |tee vector48.log
./vector 56 15000 |tee vector56.log
```

Each self-test compares 2,000 decisions with exhaustive enumeration of all 18 legal labeled 3-colorings of 1..13. Earlier versions `repair.cpp` and `strong.cpp` started at k=2 and their results are superseded by the all-unit runs.

## One arbitrary insertion followed by unrestricted edits

```sh
g++ -std=c++17 -O3 -march=native screen.cpp -o screen
g++ -std=c++17 -O3 -march=native screen2.cpp -o screen2
g++ -std=c++17 -O3 -march=native insertion.cpp -o insertion
./screen 48 <base.txt |tee screen48.log
./insertion 48 10000 <base.txt |tee insert48.log
```

For old summands x ≤ y, a conflict avoiding position p is possible exactly in two cases. Both summands precede p and the sum is after p, with old index z=x+y−1 and gap y < p ≤ z. Or both summands are shifted and the new sum is after p, with old index z=x+y+1 and p ≤ x. In either case the three old colors must coincide. All other triples avoiding p are inherited valid triples. The screen packs disjoint sets of old endpoints for a whole interval of p at a time, expiring the certificate when the earliest supporting interval ends. Near the end, the candidate differs from the original prefix in at most m−p positions apart from further edits, so m−p+R < 71 is impossible.

For every surviving (k,p), set anchor color 0 at p. Any free choice of inserted color plus at most R edits elsewhere is within R+1 edits of this anchor. The bounded solver includes all bad triples incident to p, including p+p. It forbids no color and fixes no prefix. For R=48 there are 2,106,336 slots, 27,232 removed by the endpoint argument, 2,029,492 removed by disjoint conflicts, and 49,612 completely excluded by branching with zero cutoffs.

`screen2.cpp` adds a filter for each possible final color d of position m. Equal d-colored pairs summing to m entirely before the gap are disjoint, and are disjoint from every packed old conflict of a different color. Exclude a slot only if all seven totals exceed R.

## Completed larger-radius runs

```sh
# First run the vector commands above to create vector-r56.tsv.
./overlap 56 30000 1780 1786 vector-r56.tsv |tee overlap56.log
# Group equal insertion anchors to avoid repeating long identical runs.
g++ -std=c++17 -O3 -march=native runs.cpp -o runs
./screen2 64 <base.txt |tee screen64.log
./runs 64 80000 <base.txt |tee runs64.log
python3 insertion_test.py |tee insertion-test.log
python3 insertion_test.py --runs |tee runs-test.log
python3 aggregate.py --pal56 --insert 48 64 |tee summary.json
```

At radius 56 all 4,225 indexed layouts of the seven repair seeds are excluded. The first pass had 387 cutoffs. Rechecking those cases with `overlap.cpp` cleared them all. Only entries with a negative bound from the supplied TSV are retried.

At radius 64 the Amaru insertion family is excluded completely. Of 2,106,336 slots, the endpoint test removes 8,288, disjoint matching removes 2,003,853, and complementary pairs remove 92,794. The 1,401 survivors use k=1 or k=1778. Inserting the color at p of the pre-insertion list, or the previous color when appending, gives a reference point whose radius-65 ball contains all seven inserted colors followed by 64 edits of old positions. Equal references are cached, so 355 distinct searches suffice. All finished without a cutoff. Both versions of the insertion test independently cross-check 29,952 small decisions against 24 cyclic seeds and 18 legal target colorings at modulus 13. The aggregate script checks all TSV keys against the expected search sets.

The two 46-conflict unedited gap minima are k=1,p=615,color=0 and k=1,p=625,color=5. Neither is a valid partition. No improved witness was found. The all-unit results do not constrain completely different constructions.

For a future run, `./screen2 70 <base.txt |tee screen70.log` leaves 1,544 cases across 92 multipliers. The next command is `./runs 70 500000 <base.txt |tee runs70.log`. Check cutoffs before reporting any exclusion. No radius-70 result is claimed.

The only input needed beyond this directory is the lead's `../base.json`. If the repair team's Python library directory is unavailable, install `python-sat==1.9.dev27` in a virtual environment to rerun the optional phase checks. The integer-only verification, insertion and Hamming searches use the Python standard library and a C++17 compiler.
