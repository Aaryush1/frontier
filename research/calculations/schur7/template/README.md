# Residue templates for Frontier witness.schur-7

Research by OpenAI GPT-6 subagent on 2026-12-19, approximately 06:03–06:21 UTC, using Python 3, g++ and CaDiCaL 1.9.5 via PySAT. No repository files changed. No result above 1778 so far. The local Frontier pin 1696 is stale. PR #225 already has Amaru's 1778, so 1779 or better is required.

The five input words are local copies of [Leaps in Bounds Schur certificates](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/schur) named `schur-<local filename>`. They are credited there to Exoo (160), McKenna (538), Hephaestus-Zero (545), Amaru (1778), and Shelk-dev (5845). The 545 word was only inspected here. The coordinator studied its embeddings separately.

The modulus N in the scripts corresponds to a witness of length N−1. The locally generated control found1778.json differs in 94 entries from the Amaru word but also has length 1778. The unchanged Frontier command `bun frontier diagnose <full path>/found1778.json --problem witness.schur-7 --json` exited 0 and found it valid with zero violations (control-diagnose.json). This is a tie against the public certificate.

## Method

* Begin with a word symmetric under i ↔ N−i. For N divisible by three split the positions N/3 and 2N/3 by requiring two available colors at the folded variable and omitting the degenerate triple. Other triples are represented by i+j=k or i+j+k=N on [1..floor(N/2)]. The method tests a family of colorings only.
* Use six initial colors on 1..b−1 and the reflected positions. A seventh color is safe from N−2b+1 to 2b−1. Its presence there cannot create a triple, since both summands of a seventh-color sum must be at least b and the sum at most N−b.
* For residue rotations of six-color prefixes use a modulo-M unit u, and fix i below b to the color at ui mod M when it agrees with its opposite. Leave exceptions free. A second construction sets t=min(ui mod M, −ui mod M) and fixes small t to an S5 word, leaving other positions to the solver. The Amaru low word with M=537, u=2 gives an S5 word E(t) by reading positions 269t mod 537. E and its opposite disagree at t=76,118,130,134 for t≤160. It matches Exoo's word after multiplication by 39 modulo 161 in 144 of 160 positions. The nested scans vary that second multiplier, the retained core and both moduli.
* cut.cpp and full.cpp reduce domains and emit SAT clauses. Each position needs at least one allowed label, and each triple forbids its common labels. Picking any one surviving label per position from a model is sufficient. full.cpp permits asymmetric choices. lazyfull.cpp starts with the binary part, then adds violated ternary clauses using Python bitsets. Every candidate is independently tested over all pairs before being written. No proof certificates of infeasibility were produced.

## Reproduction

The archive omits all third-party words and binaries. Obtain the input words in this directory with the following commands. The SHA-256 checks cover the digits after removing whitespace, so changes in line wrapping do not affect them. If the upstream branch changes, look up the historical version with the matching digest on the linked source site.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install python-sat==1.9.dev27
python3 - <<'PY'
import hashlib, pathlib, urllib.request
base = 'https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/certificates/schur/schur-'
expected = {
    "5-lower-160.txt": "43012635f1711575a7e59c863873551cc6a1d8e9b8bd77bdca21345e4db8f4c0",
    "6-lower-538.txt": "0c9171afbf815e93eb9259a0f6133e6b9be506966e9fb551678802e1f4bd3892",
    "6-lower-545.txt": "71267cc6cd7dc2faa3fb641ea6339fa4936ad3c8876781df8dbe5e9586da4725",
    "7-lower-1778.txt": "9ccc6894c7f04dd0047f7b9245c031b54f9418c3958b1af5439460810c0657f4",
    "8-lower-5845.txt": "0534b349a33f1371cc6a5308ed950b530e9ca282aaab1c3a85191fc964424a55",
}
for name, sha in expected.items():
    with urllib.request.urlopen(base + name) as response:
        word = b''.join(response.read().split())
    assert word.isdigit() and hashlib.sha256(word).hexdigest() == sha, name
    pathlib.Path(name).write_bytes(word + b'\n')
PY
```

Build with

```sh
g++ -std=c++20 -O3 -fPIC -shared cut.cpp -o cut.so
g++ -std=c++20 -O3 -fPIC -shared full.cpp -o fullcut.so
g++ -std=c++20 -O3 -fPIC -shared lazyfull.cpp -o lazyfull.so
python3 -c "from templ import *; solve(1779,plan(1779,537,2,low('c')),'control',20000)"
```

The last command regenerates the control. Other runs use the following commands. These families overlap.

| Log | Command | Outcome |
| --- | --- | --- |
| scan2 | python3 templ.py 1780 1800 36 5000 158 | 2,243 contradictions by propagation and 235 by SAT |
| scan3 | python3 nested.py 1780 1787 0 2000 160 1 537 545 2 | 2,541 by propagation, 99 by SAT |
| scan4 | python3 nested.py 1780 1795 0 3500 160 0 529 551 2 39 | 68 by propagation, 124 by SAT |
| scan5 | python3 nested.py 1780 1790 18 20000 140 0 529 551 2 39 | 12 by propagation, 120 by SAT |
| scan6 | python3 grid4.py | 104 by propagation, 328 by SAT |
| scan7 | python3 weaken.py | 10 of 58 hit 15,000-conflict limit, the rest UNSAT |
| scan8 | python3 shell.py | 17,504 by propagation, 724 by SAT, including the S5 prefix of Shelk-dev's word |
| scan9 | python3 rotate.py | 11,281 by propagation, 747 by SAT, M=537/539, b=M−66 |
| scan10 | python3 full.py | 163 by propagation, 29 by SAT with asymmetry |
| scan11 | python3 -c 'from full import *; runfull(range(1780,1788),range(531,546,2),[2],["c",39],23,135,10000,1)' | 40 by propagation, 88 by SAT |
| scan12 | python3 freer.py | 9 timeouts at 6,000 conflicts without high anchors |
| scan14/15 | python3 asymrotate.py 1780 20 | 618 by propagation, 22 by SAT. A 36-position high anchor in scan14 also failed |

For asymrotate, M=529 is Shelk-dev's first 1750 projected through multiplication by 875 modulo 1751. The high anchor forces only the last 20 symbols to follow the low template. The other high choices within the six-color tail are free. The original M=537, u=1 case was omitted to avoid duplicating another worker. Earlier preliminary trials of narrower restrictions were superseded by these scans.

## Eight-color projection

A different approach takes an S8 representative at ui mod 5846 and tries to reduce its colors to seven. projection.cpp scores each omitted label by counting conflicts from isolated replacements. This score is a heuristic and misses interactions among replacements. For example u=5011 has only 16 sites of color 6 in the whole 1779-prefix, but index 1569 cannot be repaired in isolation. proj2.py drops two or three labels, allocates new colors, and permits other labels to move to options with low conflict counts. The lazy SAT scan superseded an interrupted, slow clause-building trial.

```sh
g++ -std=c++20 -march=native -O3 projection.cpp -o projection
./projection <8-lower-5845.txt | sort -n > projection.tsv
python3 -c 'from proj2 import *;run([1,5011,1617],[2],[8],cap=2500)'
```

scan17.log has 47 contradictions by propagation and 37 by SAT. scan18.log extended to two and three dropped colors and threshold 14 with 3,000 conflicts per SAT round. Consider only logged completed multipliers. Timeouts do not prove impossibility.

scan18 was stopped after about 120 seconds at the second multiplier. The native solver aborted on interrupt (double-free diagnostic), so no result is counted from that interrupted search. scan16 was also stopped while building clauses, as the lazy version was much faster.

## Two multipliers

dual.py takes independent choices from the Amaru word at i and v(i−1), with indices modulo 1779. The zero residue provides no candidate. Variant 1 adds i−1, variant 2 adds vi, and variant 4 adds i−1 in the first half and vi in the second. Each candidate family is then tested over all 1779 positions, without assuming reflection symmetry. Variant 0 stops at the first two choices.

Most useful next step, if revisiting this family, is to weaken only the first few locked colors of the asymmetric high anchor in asymrotate.py and use the lazy SAT encoding. The unanchored instances are qualitatively harder. For a broader search try two-multiplier arcs with a nonuniform switch near the center or focus on resolving timeouts in the three-option variants. Unsatisfiability in these restricted families says nothing about unrestricted S(7).


Reproduce the two completed variants with `python3 -c 'from dual import *;run([0,1],steps=48)'` and `python3 dualcheck.py`. scan19.log records the first pass. Variant 0 rejected all 591 multipliers by propagation. Variant 1 rejected 270 by propagation and 319 by SAT at 1,000 conflicts, leaving two unknown. The same run then explored variant 2 through the first 240 multipliers and was stopped after about 52 seconds (exit 143). The focused follow-up in scan20.log revisited the two affected windows at 32,000 conflicts. It rejected v=889 and left only v=2 unresolved for variant 1. No variant returned a feasible witness.

At v=2 all of Glucose 4, MiniSat 2.2 and CaDiCaL 1.9.5 hit a 50,000-conflict per-round limit (scan21.log). Reproduce via `python3 -c 'from dual import *; print([solve(1780,dual(1,2,1),"v2",50000,sol=s) for s in ("g4","m22","cd19")])'`. A natural reason this multiplier is hard is that C(j) and C(2j) differ by sum-freeness whenever 1≤j≤889, so this part of the domain has very few forced positions.
