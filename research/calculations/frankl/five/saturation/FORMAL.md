# Frankl for generator size and multiplicity at most five

The theorem `FranklSquare.five_five_half` in `lean/SquareFinal.lean` concerns a finite union-closed family A on a nonempty type with A ≠ {∅}. Suppose there is a subfamily G generating A by unions such that each generator has at most five elements and each element belongs to at most five generators. Some element then belongs to at least half the members of A. Both restrictions concern G alone. The number of elements, the number of rows and the sizes of the other rows can all be arbitrarily large.

The unrestricted Frankl conjecture is still open in this work. The formal verification here is a direct Lean check of a special case against the definitions imported from Frontier.

## Replay

From this directory, use an initialized Frontier checkout with its pinned Lean 4.33.1 and run

    FRONTIER_ROOT=/path/to/frontier python3 replay.py

Keep the original layout of the shared proof modules under the Frankl directory. If the directory with `FranklGraph.lean` is elsewhere, also set `FRANKL_SUPPORT_ROOT` to that path. The script uses temporary object files. It checks fourteen graph and four-point support files, the twenty-two earlier five-point modules in `support-modules.txt`, and the 127 modules in `modules.txt`. It rejects Lean warnings, missing axiom reports, and any reported axiom other than `propext`, `Classical.choice`, or `Quot.sound`. The supplied certificates are natural numbers checked by kernel reduction. No external solver, enumeration or generator is needed for the replay. The numerical proofs are computationally substantial and a complete run can take hours.

The following optional commands regenerate the Lean certificates from the small coefficient table and search programs, using only Python and its standard library.

    python3 make_free5.py
    python3 make_root5.py
    python3 make_catalog.py

The independent integer scan in `../FIVEFIVE.md` checks a related formulation of the local inequalities. The Lean proof does not rely on that scan.

## From the global score to cells

The first part follows `../FIVE.md` and `../FIVEFIVE.md`. After deleting duplicate columns in a putative counterexample, every nonempty row contains at least three maximal columns. A subordinate has a strictly larger designated maximal column, hence has at most four supports. A point with one support is private. A maximal point is short if it occurs in some generator with exactly three maximal points. The Lean price, toll and rebate amounts in `SquareDef` are 120 times the entries of the table in `../FIVEFIVE.md`.

For a generator x contained in an output row t, take the cell of all rows s satisfying s ∪ x = t. Its nonempty deficits are H = {t ∖ s | s in this cell, s ≠ t}. A point is visible if some such deficit contains it. At each output and point, divide the net charge and top toggle credit equally among the cells in which the point is visible. Subtract a toll on toggles in every cell, and add a nonnegative incidence coefficient times the excess of absent over present occurrences. The coefficient is constant in t.

The rebate can be paid at a point p when some cell where p is forced has a second visible cell for every visible point that is either a sender or a top toggle. The global score pays a full compensating amount in every such marked cell at every forced point, even when the rebate was unnecessary. `SquareToken` shows that a point lost on some input, but not itself sending, earns the rebate. `SquareGlobal` and `SquareBridge` assemble the estimates. Strict rarity at every point would make the global sum strictly positive.

## Local certificates

A tile records the size, chosen dominators, private and short flags, and incidence coefficients. `SquareCatalog` proves coverage by 36 labeled tiles. Compared with the 34 profiles of the separate scan, this counts both orders of two subordinates when one is private. All nonempty deficits must obey the dominator restrictions. H is closed under taking nonempty intersections. In a search branch L ⊆ H ⊆ U the two children either require a particular deficit and its nonempty intersections with L, or remove it from U. In the upper estimates, an optional row contributes at most its positive gain. A known neighboring deficit can already charge a toggle against that gain. The proof for each branch applies to every H matching the branch.

* When H is empty, the sum of the incidence coefficients pays the maximum possible compensation for forced points.
* When H has a nonempty common intersection R, all visible costs have one common divisor. A short surcharge can occur only for deficits contained in the chosen short support. `SquareWidth` bounds the number of their labels by the number of usable subordinates plus at most three short maximal points. `SquarePanel` can use either this cap or the number of eligible rows. The subordinate estimate can use the entire price on each input. There are 11,481 rooted parameter cases, and the supplied search contains 15,827 nodes.
* When H has empty common intersection, no point in the generator is private. Every sender or singleton deficit has at least two visible supports. `SquareSample` sometimes forces a third by testing which traces a unique other support could have. The cheaper tests in `SquareMachine` suffice for most branches. At a fully specified leaf, `SquareRun` can require the same divisor for a particular sender and all points lost in its inputs. This uses the shared visibility argument in `../FORMAL.md`. The 23 possible tiles in this case give 151,377 nodes, including 758 fully specified tests.

The 81 modules named `SquareNum*` encode the empty-intersection cases, grouped in `SquareFreeCert`. The eleven modules named `SquareProof*` check the nonempty-intersection and empty-family cases. `SquareFinal` combines the resulting theorems with coverage and the abstract argument from `SquareBridge`.

This work was developed by OpenAI GPT-6 on the team's earlier graph and four-point argument. Lean, Mathlib and Python were used in the proof. C++, NumPy, SciPy and HiGHS were also used in exploration. No priority claim is made.
