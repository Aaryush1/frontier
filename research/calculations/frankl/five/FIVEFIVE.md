# Size and multiplicity five

## Status and claim

This is a mathematical argument with a finite integer calculation. [A Lean proof of the same conclusion](saturation/FORMAL.md) extends the [multiplicity-four proof](FORMAL.md) and checks separate certificates. The extension here uses two additional observations about forced points and supports. The argument does not give unrestricted Frankl.

Let A be a finite union-closed family on a nonempty ground set, other than {∅}. Assume G ⊆ A generates A by unions, every member of G has at most five points, and every point belongs to at most five members of G. Then some point occurs at least half the time in A.

As in `FIVE.md`, assume strict rarity and discard duplicate columns and unused points. The hypotheses are preserved. Use P for the remaining maximal points under inclusion of columns. Every nonempty row contains at least three maximal points. Each subordinate u has a chosen maximal dominator h(u) in every row containing u. It has at most four supports, since every generator through u is a generator through h(u), and the two columns differ. Call a subordinate private if it occurs in just one generator. At most one private point lies in any generator.

A generator is short if it contains exactly three maximal points. Call a maximal point short if it belongs to some short generator. For each short point choose one such generator. These choices are made once, independently of the cells below. Use the following costs.

| Point type | Price W | Toggle coefficient T | Rebate G | Multiplicity bound L |
|---|---:|---:|---:|---:|
| Other maximal | 27 | 18 | 9 | 5 |
| Short maximal | 34 | 13 | 8 | 5 |
| Shared subordinate | 2 | 6 | 2 | 4 |
| Private subordinate | 0 | 0 | 0 | 4 |

## Sending costs and accounting for locks

An absent p at s is unavailable if s∪{p} is absent from A. A present p at t is locked if t∖{p} is absent from A. Every other occurrence is in a toggle pair. An input s at t for p is unavailable and t is a minimal extension of s containing p.

From each unavailable s for p send the following costs to its minimal extensions.

* For an ordinary maximal p send 27/2 per extension. There are at least two extensions by maximality.
* For a short maximal p send 13 per extension and 8 extra along one extension contained in the union of s with the chosen short generator.
* For a shared subordinate p choose two distinct supporting generators. For each, send 1 to an extension inside its union with s. The extensions may coincide.
* At a private point send nothing.

This sends at least W per unavailable occurrence. Subtract W per locked occurrence. The resulting total is positive, since each point is strictly rarer than half, and at least one point has positive price.

Use the cells, deficits, atoms, shells, blocks and senders of `FIVE.md`. For a generator x ⊆ t the cell consists of s∈A with s∪x=t. The deficit is t∖s. A point in x is forced if all rows of the cell contain it. At a visible block B with sender set Z, let m be the number of inputs per sender and c the number of active supports through a sender. Here active means contained in t. Each generator through any sender contains the entire block whenever it is active. This follows by adjoining the generator to every input. Thus the count c is common. Distinct blocks are disjoint. Divide the net block cost equally among its c visible cells. A lost lock outside visible blocks can receive a deduction of W/L in this cell, since at most L supports can make the deduction.

In each cell add α times the excess of absences over presences of each point, using the incidence table in `coeffs5.py`. Entries are nonnegative and independent of t, so the sum of these adjustments is nonnegative under strict rarity. Subtract T per toggle pair in the cell and add LT per toggle ending at t, divided over all active supports for its toggled point. This adds a nonnegative amount globally because the endpoints of a toggle always share a cell at any fixed supporting generator. For a block sender the LT credit uses the same divisor c as its block.

## Rebate from forced points

Consider one global block B with senders Z and an optional point q∈B∖Z. The atom Z is itself a deficit, so there is an active generator z containing q and contained in t∖Z. In the cell of z at t, every row contains Z. Every such row must contain all of B. Indeed adjoining a row with a sender to any input missing q yields an intermediate extension unless that row contains q.

Mark the forced point q in this cell of z. Charge G(q) at this mark and subtract G(q)/c in each visible cell of B. The sum is unchanged. Distinct blocks cannot mark the same point at t. More generally, every active support through q contained in t∖Z can be marked, with one corresponding rebate per mark.

In any cell receiving a mark, every nonforced point has at least two active supports. To see this, let z be its generator and q the marked point from B. A nonforced point r in z lies outside B, since B is forced there. Choose an input for B missing q. It contains r because its deficit lies in B, so it provides a support of r missing q, different from z. In an upper bound we may charge the full G on every forced point of a marked cell, and raise the lower bound on the active-support counts of nonforced points to two.

## Trace bounds

Write F for the projections of the cell rows onto x. For each p define C(p) to be one plus a lower bound on the number of projected supports covering all proper members of F through p. A projected support is a proper subset w of x containing p with w∪f ∈ F for all f ∈ F. This is a necessary condition on every active support whose projection is proper. It follows by adjoining the support to cell rows. Thus C(p) bounds the number of active supports through p from below, counting x itself. For example C=1 when there is no proper row through p. Otherwise C≥2, and C≥3 when no single projected support can cover all proper rows through p.

For a block use the common denominator c in the range from the largest sender C, raised to two in a marked cell, to four. The upper bound follows from the subordinate multiplicity bound or maximality, which forces a maximal sender to have some support omitting a second block point. When |B|=5 or x contains a private point, the upper bound is one. Apply the lower bound for the LT credit outside a block as well.

The extra 8 at a short sender p can reach at most the following number of its m inputs. Let S be the short maximal points in x, U the subordinate points, J = S ∪ {u∈U : h(u)∈S}, a=|Z|. The chosen generator contains only points eligible for J among points of x, and at most three of S. If Z is not contained in J or |Z∩S|>3, none of the extra costs can reach this cell. Otherwise put

    k = |B∩J| − max(0, |B∩S| − 3).

The upper bound is min(m, 2^(k−a) − [a=1]). Indeed the input deficits must be distinct subsets of B in the chosen generator, each containing Z and having at least two points. For a shared subordinate the two selected supports each allow at most m contributions. If |B|=5, at least one support intersects B in at most four points, so for it use min(m, 2^max(0,4−a) − [a=1]).

## Exact check

The verifier enumerates all projected union-closed cells F containing the full row, up to permutations of at most five labels. It then enumerates subordinates and their possible designated dominators, private choices, short flags, and whether a cell received a mark. It maximizes over each block divisor separately. All scores are scaled by 120 to clear denominators. The coefficients are constant on each role in a labeled generator, independent of its output row.

The profile key in `coeffs5.py` consists of generator size, number of subordinates, number of assigned dominators, private flag, the short flags of the designated dominators, and number of other short maximal points. A private subordinate is ordered first. If two subordinates have distinct designated dominators then all three maximal points are short, so their order does not affect the profile. P in a table entry denotes an ordinary maximal role with short flag, H denotes a designated dominator with its short and private-domination flags, U a subordinate with its private flag and dominator's short flag. This includes all possibilities after the reduction above.

The integer check gives nonpositive scores in every case, contradicting the positive total. To reproduce, place `family.cc`, `coeffs5.py` and `verify5.py` in the same directory, then run

    g++ -O2 family.cc -o family
    for d in 3 4 5; do ./family "$d" > "F$d"; done
    python3 verify5.py

The method and code were developed by OpenAI GPT-6 building on the team's earlier block arguments. Exploration used Python, NumPy, SciPy, HiGHS, Lean and C++/g++. The final scan needs only C++ and the Python standard library. No priority claim is made.
