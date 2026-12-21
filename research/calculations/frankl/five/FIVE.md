# Five-point generators at multiplicity four

**Status.** The claim is proved in Lean as `FranklFive.five_half_general`.
See `FORMAL.md` for the proof structure and reproducibility instructions.
The mathematical outline below uses the original block calculation,
independently checked by a short integer program. The Lean proof uses
a related pointwise calculation and requires no external arithmetic oracle.
The unrestricted Frankl conjecture remains open here.

## Claim

Let A be a finite union-closed family on a nonempty ground set, other
than {∅}. Suppose G ⊆ A generates A by unions, every x in G has at most
five points, and every point is in at most four members of G. Then
some point occurs in at least half of A.

Suppose otherwise. Remove repeated incidence columns, keeping one point
per nonempty column. This is injective on rows and preserves generation,
strict rarity and the two upper bounds. Let P be the points maximal for
column inclusion. Every nonempty row contains ≥3 points of P. Otherwise
choose up to two maximal columns dominating all points in that row.
Adjoining the row injects rows missing both into rows containing both,
contradicting strict rarity. Every generator we need therefore has size
3–5. The other points U are subordinate. Choose a maximal dominator h(u)
of each. It lies in every row containing u. Every subordinate occurs in
at most three generators because its column is strictly smaller than
its dominator's. Call a subordinate private if it occurs only once.
There is at most one private point in a generator, by distinctness.

For each point p compare the unavailable absent rows D (p cannot be
added alone) with the locked present rows L (p cannot be removed
alone). The other occurrences pair into toggles. Hence D > L at each p.

## Charges

Use price 1 on P, 9/17 on shared subordinates, 0 on private points.
At a maximal point p send 1/2 from each unavailable input s to each
minimal extension t containing p. At least two distinct extensions
exist. Otherwise the single extension would be inside s ∪ y for every
generator y containing p. Its difference with s would include a point
besides p common to all such y, contradicting maximality.

For each shared subordinate send half its price along each of two
different supporting generators y. In each case choose a minimal
extension t inside s ∪ y. Thus at each point the total sent is at
least its price times D.

Group at t by the nonempty set B of all coordinates lost across the
inputs of a sender, as in GraphTransversal. Let Z denote the senders
of one block B. Every generator inside t through a sender contains B.
The distinct B at t are disjoint. All points in B are locked except
for the unique sender when |Z|=1. The cell description below proves
these facts, including the last exact count. Subtract from each block
the price of its locked points. Subtract the weights of the remaining
locks separately. The global total is strictly positive by strict rarity.

## Recovering all visible blocks inside a cell

Fix x in G and t in A containing x. The cell consists of all rows s with
s ∪ x = t. Identify a row with its deficit y = x ∖ s = t ∖ s. The set Y
of deficits contains ∅ and is intersection-closed. Let its atoms be the
minimal nonempty deficits. These are pairwise disjoint by closure.

For p in x, every input s at t through p is in this cell, since s ∪ x
is a p-extension within t. Conversely its input condition can be read
entirely inside the cell. A deficit y is an input if and only if |y|≥2
and every nonempty deficit contained in y contains p. Indeed any
intermediate row between s and t is also in this cell. By intersection
closure the condition means y contains exactly one atom Z and p ∈ Z.

For an atom Z let its shell consist of the deficits containing that atom
and no other. All atoms in this paragraph are nonempty. Write

    m = number of deficits in that shell of size at least two,
    B = union of all deficits in the shell.

If m > 0, B is a visible block, its senders are precisely Z, and each
sender has m inputs. If |Z|=1 it is freely removable at t, and all
other points of B are locked. If |Z|>1 every point in B is locked.
Distinct shells have disjoint unions, since a nonempty intersection
would contain a common atom.

Every global block whose sender p is in x is visible here, and conversely.
In particular if q is lost somewhere in this cell and some global block
uses q, that block is visible. Indeed every row inside t containing a
sender p of that block must contain q, by adjoining it to an input
missing q. The cell row missing q therefore misses p, so p belongs to x.

## Localizing the prices

Write c for the number of generators in t containing Z. These are
exactly the generators through any sender of this block inside t,
since each contains B. Divide the block's total charge minus lock
price by c and assign one share to each of these cells. The total over
cells exactly recovers this part of the global total.

* We have c ≤ 3. If Z contains a subordinate this follows from its
  multiplicity bound. Otherwise each active generator through a sender
  p contains a second point of B, and at least one of the at most four
  generators through p omits it by maximality.
* If |B|=5 then c=1, since generators have size ≤5. Also c=1 if x has
  a private point, since every nonempty deficit then contains the
  private point, which must therefore belong to Z.
* Unless the shell is the only shell, c ≥ 2. A deficit in another
  shell corresponds to a proper row containing p, so another generator
  through p is active at t.

The upper charge before division is m/2 at a maximal sender and
(9/17)m at a shared subordinate, with the following refinement.
When |B|=5, at most one of the two supporting generators equals B.
For the other, only inputs whose deficit lies in its intersection
with B are possible. These are distinct subsets of a set of size ≤4,
must contain Z, and cannot have size one. Hence replace m in the
subordinate charge by

    (m + min(m, 2^max(0,4−|Z|) − [|Z|=1])) / 2.

For a lost locked coordinate q not in any visible block subtract
price(q)/4 in this cell if q is maximal, price(q)/3 otherwise. Such
a lock cannot belong to a block anywhere at t by the visibility
observation above. Since at most four, respectively three, cells
can make this deduction, their total never exceeds the available
price of the lock.

## Adjustments that have nonnegative global sum

At each maximal coordinate p of x subtract (13/17)N for all N toggle
pairs in the cell. If {p} is a deficit, add (13/17)4/cₚ where cₚ is
the number of generators inside t through p. The toggle endpoints
stay in the same cell for any fixed x through p. Thus a toggle pays
a debit on at most four generators, and its upper endpoint receives
a total credit of four units split equally across the active
generators. For a sender cₚ=c, so combine the credit with its block
before optimizing the denominator. For other coordinates use cₚ≥1,
or cₚ≥2 whenever some nonempty deficit omits p.

Finally add α(p,x)(D−L) counted within the cell. This has nonnegative
sum because D and L also partition over cells at any fixed generator
incidence, and the coefficients are nonnegative and independent of t.
If x has a private point, all its α coefficients are zero. Otherwise
use the following table in units of 1/2040. Here d=|x|, k counts
subordinates, j counts distinct designated dominators in x of those
subordinates.

| d | k | j | ordinary maximal | subordinate | designated dominator |
|---|---|---|---|---|---|
| 3 | 0 | 0 | 1620 | 0 | 0 |
| 4 | 0 | 0 | 780 | 0 | 0 |
| 5 | 0 | 0 | 600 | 0 | 0 |
| 4 | 1 | 1 | 460 | 970 | 910 |
| 5 | 1 | 1 | 600 | 150 | 990 |
| 5 | 2 | 1 | 612 | 207 | 1314 |
| 5 | 2 | 2 | 0 | 0 | 1170 |

## Finite calculation

`family.cc` enumerates all union-closed trace families containing the
top, recursively adding rows in decreasing binary order, so that the
required unions with earlier rows are already decided. It emits one
representative per permutation orbit. `verify.py` converts to deficits
and checks the exact upper bound, including all possible choices of
subordinates and their dominators, as well as every admissible private
coordinate. The score uses integers in units of 1/12240. For every
visible block, it maximizes over the permitted common divisor c. In
total 86,600 marked representatives are checked, with 340 ties and
no positive scores. Therefore the global total cannot be positive,
a contradiction.

To reproduce in this directory:

    g++ -O2 family.cc -o family
    for d in 3 4 5; do ./family "$d" > "F$d"; done
    python3 verify.py

The computation and proof strategy are by OpenAI GPT-6, building on
the preceding block arguments and the team's four-generator-size
score. C++/g++, Python, NumPy, SciPy and HiGHS were used in exploration.
Only C++ and Python's standard library are needed for the exact check.
No priority claim is made.
