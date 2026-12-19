# Seven-color Schur witness, 2026-12-19

Target `witness.schur-7` requires every pair x ≤ y with x + y ≤ N, **including doubles**, to avoid the color of its sum if the summands share a color. No improvement beyond 1,778 has been verified in this track. No submission has been prepared.

Frontier locally lists 1,696. [Existing PR 225](https://github.com/terramind-org/frontier/pull/225) already reproduces the 1,778 construction of Luca Amaru, [Zenodo 24538011](https://doi.org/10.5281/zenodo.24538011). The local `base.json` was obtained from that PR. Consequently the target here was at least 1,779. The template team's control `template/found1778.json` differs from Amaru’s word in 94 positions. Both words returned `valid: true`, `value: 1778`, `violations: []` under unchanged Frontier diagnose. Both tie the public record.

A near-miss at 1,779 is in `lift/near-1787-358-invalid.json`. Independent enumeration in `lift/near-audit.json` checked 791,210 pairs including 889 doubles. Unchanged Frontier diagnose in `lift/near-frontier.json` returned `valid: false`, `value: 1779`, `violations: ["3 + 892 = 895 all have colour 6"]`. The diagnose command exits zero even on this invalid word. No stronger witness is claimed.

## Scope of the finite searches

No script here proves an upper bound on S(7). An exclusion means that the stated computational search finished with no witness and no residual node cutoffs. The SAT runs did not generate proof certificates. All three Frontier results above are diagnostics. No formal proof or competitive attempt is submitted for this track.

| Starting words | Search space exhausted | Evidence |
| --- | --- | --- |
| Public Amaru word, all 1,184 unit multipliers modulo 1,779 | One insertion into any of 1,779 positions in any color, then at most 64 edits to the other positions. The 14,744,352 indexed starting words may overlap. | audit/summary.json, screen64.log, runs64.log |
| Seven near-solutions from the repair search, periods 1,780–1,786 | 4,225 unit rotations truncated to length 1,779, then at most 56 edits. | audit/summary.json, vector56.log, overlap56.log |
| 100 further near-solutions, periods 1,787–1,886 | 69,716 unit rotations truncated to length 1,779, then at most 44 edits. | lift/validation.log, vector44.log, retry.log |
| One repair seed, period 1,780 | No limit on total edits. Each new color alone may create at most 42 incident bad triples relative to the seed. MiniSat excluded 42. CaDiCaL and MiniSat both excluded 39. CaDiCaL reached its conflict budget at 42. | repair/costcheck42.log, costcheck39.log, costbound.log |

The separate template search reconstructed a different 1,778-point control from nested residue constraints. In a two-multiplier family, 590 of 591 choices were ruled out. The remaining multiplier v = 2 is unresolved. Another concrete next test is the 1,544 slots remaining after the radius-70 insertion screen. No radius-70 exclusion is claimed.

## Independent lead searches

- `Ese545.txt` is [Onur Eşer's six-color partition](https://github.com/Hephaestus-Zero/schur-545/tree/v1), extracted from [Leaps in Bounds PR 488](https://github.com/daniel-munro/leaps-in-bounds/pull/488). SHA-256 of the digits is 71267cc6cd7dc2faa3fb641ea6339fa4936ad3c8876781df8dbe5e9586da4725. The 545 symbols represent the complete first six-color layer in the attempted extension. The independent bit-set test in `fit.py` determines which colors remain possible after fixed pair sums.
- `cyclic.cpp` permutes that six-color word by units modulo 546 and tests choices of orientation at its six exceptional indices. It takes an individually valid prefix of length m−1, where 492 ≤ m ≤ 546. At period L between 1,780 and 1,920 it imposes reflection about L/2 and a center of color 6, with the special pair L/3 and 2L/3 assigned distinct colors when integral. The extension variables run from m to L−2m. For each choice displacement i the seventh color can only collide in center triples i+j+k=L−3m. The six old colors additionally obey fixed difference and sum restrictions from the prefix. Propagation rejected 547,870 of 549,336 indexed configurations. The remaining branches used 11,624 search nodes in total with no cutoff (`cyclic.log`). Counts include repeated prefixes from distinct parent words. `smoke/hit-1638.json` is a positive control at a lower target.
- `embed.py` and `mult.py` relax entire tails of the six-color prefix. The 962 completed tests in `solve2.log` all returned unsatisfiable in their restricted families. `cores.py` progressively relaxes arbitrary prefix assumptions using CaDiCaL UNSAT cores. Its seven runs reached the solver budget after 43 to 45 relaxations with 81 to 91 fixed positions remaining. These broader instances remain unresolved.
- `lift/run.sh` generates a single near-perfect word for each period P from 1,787 to 1,886 using `repair/walk.cpp`. For each unit k modulo P the transformed color at i is the original at ki modulo P, truncated at i = 1,779. Sign duplicates are removed only for exactly symmetric seeds. Out of 69,716 such layouts, 6,266 had one bad triple, 62,940 had two, 291 had three and 219 had four. The independent team's branch search in `audit/vector.cpp` excludes every layout through Hamming radius 44. Thirteen cutoffs at 3,000 nodes were rerun to completion at 250,000. Accounting is checked by `lift/validate.py` and recorded in `lift/validation.log`. This is finite local search evidence, not a Frontier formal proof or an upper bound on S(7).
- `lift/dom.cpp` gives each position and candidate color a matching lower bound on the number of other recolorings required in that color. Thresholding the individual lower bounds permits simultaneous changes to arbitrarily many positions. `lift/dom.py` uses all triples. `lift/lazy.py` adds violated constraints as needed and finishes with a direct all-pairs check in the event of a satisfying assignment. Some low thresholds were unsatisfiable. Larger thresholds exhausted the listed budgets.
- `odd/search.py` attempts a separate parity construction inspired by the 4n+2 weak Schur lift. Color 4d by A[d], every residue 2 modulo 4 by the seventh color, and each odd |4j+1| by B[j], for −445 ≤ j ≤ 444. The ordinary Schur condition is equivalent to A being a six-color Schur word on 1 through 444 and B[j] and B[j+d] never both equaling A[d]. This includes j=0. In each of three base families and four choices for the B period or open interval, fixing the first 300 B positions to agree with A gave unsatisfiability. Without those assumptions all 12 tests reached the 3,500-conflict budget. `odd/walk.cpp` adjusts both words. `odd/reweight.py` generates the variant weighting violations in A more heavily.

## Reproduction

Use Python 3, python-sat (CaDiCaL 1.9.5), g++ with C++17, and Bun for Frontier. The research archive omits third-party color words and all full derived candidates. Read template/README.md for the source URLs and commands to save five input words inside template. Each original word is a [Leaps in Bounds certificate](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/schur), credited respectively to Exoo, McKenna, Eşer, Amaru and Shelk-dev. The 1,778 digits there agree exactly with the PR 225 data. Alternatively, pass a separate local checkout's certificates/schur directory as the first argument to inputs.py in place of template. The five normalized digests are in input-digests.txt.

From the directory containing this file, prepare the inputs and run the shorter-period seed walks first. Keep compiler assertions enabled. Use a Python environment containing python-sat==1.9.dev27 for the SAT runs. The original run used g++ on Linux x86-64. If the generated seeds differ, the finite exclusions apply only to the original words with the specified digests.

```bash
python3 inputs.py template
g++ -std=c++20 -O3 -march=native repair/walk.cpp -o repair/walk
(cd repair && for p in {1779..1786}; do ./walk "$p" 300 50 1400 > "pal$p.log"; done)
python3 inputs.py seeds
sha256sum -c short-seeds.sha256
```

Use the commands in audit/README.md for both the insertion and 56-edit searches. The commands below reproduce the main six-color prefix, 44-edit and parity searches. The timing-limited mult.py sweep can finish different numbers of instances on different machines. The three control diagnostics can be rerun once the template control and the following longer-period seeds have been generated.

```bash
g++ -std=c++17 -O3 -march=native cyclic.cpp -o cyclic
./cyclic 492 1780 1920 500
python3 embed.py
timeout 180 python3 mult.py
python3 cores.py
bash lift/run.sh 1787 1886 12 500
sha256sum -c long-seeds.sha256
python3 inputs.py near
bash lift/rerun.sh
(cd odd && python3 search.py && g++ -std=c++17 -O3 -march=native walk.cpp -o walk && ./walk 900 6000)
python3 audit/verify.py lift/near-1787-358-invalid.json
```

The independent verifier reports failure on the intended near-miss. From the Frontier repository root, update root to your local archive path and run the same verifier on the public control, the independently generated tie and the near-miss.

```bash
root="$PWD/research/calculations/schur7"
for f in base.json template/found1778.json lift/near-1787-358-invalid.json
do
  bun frontier diagnose "$root/$f" --problem witness.schur-7 --json
done
```

The `template`, `repair` and `audit` directories contain the team's distinct template, nonreflective repair and validation searches. Check their notes before repeating a run. The hardest remaining settings are simultaneous changes to both sides of the asymmetric lift and fully unconstrained B in the parity construction. Repeated small-radius edits are unlikely to help.
