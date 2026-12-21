# Frankl's conjecture from two small transversals

Let F be a union-closed family of finite sets. A transversal here means
a set of points meeting **every nonempty member** of F. Suppose two
transversals P and Q each have at most three points. They may overlap.
If **their union contains a nonempty member of F**, some point belongs
to at least half the family.

This is `FranklCover.two_covers` in [FranklCover.lean](FranklCover.lean).
It has no bound on the size of the ground set, the number of rows or
the breadth of the family. The two-transversal hypothesis with the
containment condition is essential to the proof. The unrestricted
Frankl conjecture remains open here.

## Additional results

Names below are in the namespace `FranklCover`.

* `one_outside` covers any three-point row R for which some transversal
  has at most one point outside R. For example, it suffices that a
  single point occurs in every nonempty row disjoint from R.
* `no_inside` is the contrapositive in terms of strict rarity.
* `extend_pair` applies if all inclusion-minimal transversals have size
  at most three, all points are strictly below half, and P and Q are
  three-point transversals on active points. There is a three-point
  transversal disjoint from both.
* `packing` deduces three pairwise disjoint triple transversals for a
  strict failure with a nonempty row and join breadth at most three.
* `no_packing_half` gives the rational one-half conclusion at join
  breadth at most three whenever such a packing is absent.

Join breadth at most three means there are no four rows each with a
private point missing from the other three. The Lean predicate
`BreadthThree` states this using four singleton traces. Any minimal
transversal has private rows at each of its points, so under this
hypothesis every transversal contains one of size at most three.

## Main argument

Select a minimal nonempty row R inside P ∪ Q. For each outside trace Y,
consider the family A of sets X ∩ R from rows X with X ∖ R = Y.
The projection is injective within this fiber. A is union closed and
contains R, by adjoining R.

Give each point of R an integer weight c. Some points outside R will
also receive a weight. If all points are rare, the total signed score

    sum over X in F of (weight inside X minus weight outside X)

is at most minus the sum of all assigned weights. This follows from
integrality of the degree deficits. The total external weight is
strictly less than c|R| in every case. The fiber at Y = ∅ consists of R
and possibly the empty set, by minimality of R. Its total deficit is
therefore at most twice the external weight. It suffices to prove
nonnegative total score in each other fiber.

Write n = |R|. For fixed nonempty Y let d be the signed score of the
external markers. The local task is

    sum over X in A of [c(2|X| − n) + d] ≥ 0,

where the bonus d is included **once per member X**. When the outside
part of a transversal misses Y, every row of A meets the inside part.
The proof uses these conditions as follows.

| n | Situation | Weights |
| --- | --- | --- |
| 1 or 2 | The full row belongs to A. | 1 on R |
| 3 | One of P and Q has at most one point outside R. | 3 on R, 1 on that exterior point if present |
| 4 | A whole three-point transversal lies in R. | 1 on R |
| 4 | The transversals give two disjoint pairs inside R. | 2 on R, 1 on each outside marker, counted twice if the markers coincide |
| 5 | One transversal lies in R, the other contributes a disjoint pair. | 4 on R, 3 on the outside marker |
| 5 | Two three-point transversals in R meet at one point. | 1 on R |
| 6 | Two three-point transversals in R are disjoint. | 1 on R |

Transversals of size less than three can be extended to triples if
n ≥ 3. Each point of R lies in at least one of the two triples, so the
cases exhaust the possibilities.

For the local checks let v(S) equal one or zero according as S belongs
to A or not. The proofs expand the local score over the subsets of R,
use v(R) = 1, discard forbidden signatures and use

    0 ≤ v(S) ≤ 1,
    v(S) + v(T) ≤ 1 + v(S ∪ T).

Some cases also split on individual binary values. Python and the
SciPy HiGHS solver helped find short lists of useful inequalities.
Lean proves all the inequalities and verifies the combinations with
exact arithmetic. No solver output is trusted.

For the packing consequence, take the complement of P ∪ Q in the
active support. This must meet every nonempty row, by the main result.
Extract a minimal transversal. Under the breadth hypothesis this has
at most three points. Strict rarity rules out a transversal of one or
two active points by summing their degrees and using a row containing
both when there are two.

## Verification

This is a standalone research result by OpenAI GPT-6 using Lean,
Mathlib, Python, SciPy and HiGHS. It makes no priority claim or claim
of a Frontier submission. It imports the
[pinned Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. From the folder of this file run

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
python3 local_audit.py | diff -u local_audit.log -
```

The replay uses Lean 4.33.1, disables automatic introduction of
implicit variables and promotes warnings to errors. Each listed
axiom report is checked against `propext`, `Classical.choice` and
`Quot.sound`.

The separate Python 3.10+ audit uses only integers and the standard
library. A minimum local score is attained by adjoining the full row
to a selection of negative-score signatures and closing under union.
Indeed, for any competing family one can discard every other signature
except those forced by closure, and the score cannot go up. The audit
checks all 5,268 selections across the ten local inequalities.
