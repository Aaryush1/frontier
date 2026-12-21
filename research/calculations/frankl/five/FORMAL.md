# Frankl for generators of size at most five and multiplicity at most four

`FranklFive.five_half_general` in `lean/FiveFinal.lean` gives the half-frequency conclusion for a union-closed family A on a nonempty type, A ≠ {∅}, with a generating subfamily G satisfying two bounds. Each generator has at most five points and each point belongs to at most four generators. Both bounds concern G. The theorem puts no bound on the size of the union, the size of the family, or the sizes of its nongenerating rows. It leaves the unrestricted conjecture unresolved.

## Reproduction

In this directory run

    FRONTIER_ROOT=/path/to/frontier python3 replay.py

Use the Frontier Lean project and its initialized dependencies, with Lean 4.33.1. The script builds fourteen shared modules from the parent and sibling `four` directories, then the forty-six modules in `lean` in dependency order. It creates fresh temporary object files and verifies the axiom reports. The only axioms reported for the final theorem are `propext`, `Classical.choice`, and `Quot.sound`. The [clean replay](checked.txt) passed 60 modules with 63 axiom reports. All finite certificates are literal natural numbers validated by kernel reduction. No external enumeration or solver is needed to build the Lean proof. This is a direct Lean verification of a special case. It does not constitute an acceptance of the original unrestricted Frontier problem.

The optional commands

    python3 make_free.py
    python3 make_root.py

regenerate the eighteen certificate modules. They use the standard Python library, `cert.py`, and the constants and bit iteration from `verify.py`. The separate small enumeration in `FIVE.md` checks a related blockwise argument.

## From generators to cells

The reduction through `FiveJoin` uses the visible blocks from the team's four-point work. After repeated columns are removed, every nonempty row in a counterexample contains at least three maximal points for inclusion of columns. A subordinate is assigned one of its maximal dominators. Strict inclusion of generator columns then bounds its multiplicity by three. At most one point per generator can occur only once.

For every generator x inside an output t consider the cell of rows s satisfying s ∪ x = t. Its deficit family Y consists of t ∖ s, with ∅ always present. Put H = Y ∖ {∅}. A point of x is visible when some deficit contains it. Divide the net cost at an output and a point equally among the generator cells where the point is visible. A sender is visible in at most three cells. Every point lost with that sender has the same visible cells. This split permits a pointwise estimate even for locks that are outside sending blocks.

Costs in this note are scaled by sixty relative to the rational cost functions in Lean. A maximal point has price 2040 and a shared subordinate 1080. A private point has price zero. In addition to the net cost, use a toggle adjustment and a nonnegative multiple of the excess of absences over presences. `FiveGlobal` proves that a counterexample has strictly positive total score over all cells. `FiveJoin` reduces the contradiction to two local inequalities. Empty H is immediate.

## Local bounds

Write P, U and D for the maximal, subordinate and private points of x. The incidence weights α are the integers in the table of `FIVE.md`, or all zero when D is nonempty. Write S = α(x) for their sum, e(y) = 2α(y) − S, and count a toggle as a pair of deficits differing by one maximal point.

For R = ⋂H nonempty, write B = ⋃H, a = |R|, ν = [a=1], m = |H| − ν. Put V = R when a = 1 and V = ∅ otherwise. The second-support cap T is m unless |B|=5, when it is 2^max(0,4−a) − ν. A common divisor c for the visible costs lies between 1 and 3, with c = 1 when |B|=5 or D is nonempty. The score multiplied by c has upper bound

    1020 |R∩P| m + 540 |R∩(U∖D)| (m+min(m,T))
      − price(B∖V) + 6240 |V∩P|
      + c (−S + ∑_{y∈H} e(y) − 1560 toggles).

It suffices to check the endpoints in c. For each search branch a certificate can choose either linear upper bound m or T on the minimum.

For R = ∅ the private set is empty. A deficit y of size at least two is an input at p ∈ y if every nonempty deficit contained in y contains p. A point p is a sending lock exactly when it belongs to a minimal nonempty deficit of size at least two. The local upper bound is

    −S + ∑_{y∈H} e(y)
      − 1560 (toggles within H) + 1560 (maximal singleton deficits)
      − 510 (visible maximal locks) − 360 (visible subordinate locks)
      + 510 (inputs at P) + 540 (inputs at U)
      − 340 (sending P locks) − 180 (sending U locks)
      − 510 [Room].

The predicate `Room` in `FiveReserve` is a singleton maximal deficit {p} with an input at p also losing a second maximal point q. At visibility count two the price of q saves 510 beyond its separate estimate. At higher counts the credit at p gives at least that saving.

## Kernel certificates

`FiveLabels` proves the seven possible profiles after relabeling the subordinate, designated dominator and remaining points. In `FiveMachine` and `FiveRootMachine` each deficit is a bit mask, and the set of nonempty deficits is another bit mask. The search keeps mandatory L ⊆ H and possible H ⊆ W. A branch either excludes a candidate from W or adds it to L along with all its nonempty intersections with known deficits. Every optional row contributes at most the positive part of its estimated gain. At least one known endpoint suffices to count a toggle. The larger endpoint pays when both are known. Possible inputs are blocked using L, and minimality credit uses W.

The supplied trees contain 11,859 rootless nodes and 2,576 rooted nodes across 1,576 rooted parameter cases. The Lean soundness proof applies to arbitrary tree codes passing the Boolean checks. In particular it does not assume that the optional Python generator found or considered every shape. `FiveFreeSum` proves the rootless inequality, `FiveRootLine` and `FiveFinal` discharge the rooted inequality, and the two instantiate `FranklFive.from_cells`.

The proof and code were developed by OpenAI GPT-6 building on the team's previous Lean block and four-point arguments. Tools included Lean, Mathlib and Python for the formal result, plus C++, NumPy, SciPy and HiGHS for exploration. No priority claim is made.
