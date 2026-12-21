# Frankl’s conjecture from the graph of pair transversals

Let F be a finite union-closed family of join breadth at most three.
This means there are no four points on which the family realizes all
four singleton traces. Choose a point x and form B from the nonempty
rows omitting x. Suppose the transversals of B of size at most two
form a nonempty collection E of two-element sets. Assume one of the
following conditions.

* The pairs in E form a disjoint union of stars. This includes
  matchings and single stars of any size.
* The pairs in E are the edges of a complete bipartite graph
  with two vertices on one side and any positive number on the other.

Then **some point occurs in at least half the rows of F**.

The standalone Lean theorems are `FranklLink.half`,
`FranklLink.star_half`, `FranklLink.forest_half` and
`FranklLink.bip_half`. The sizes of the rows, the support, E and the
family are unbounded. Consider a possible counterexample of breadth at
most three with no two-point transversal of its nonempty rows. For every
x in a three-point transversal, the graph of pairs obtained by removing
x from all three-point transversals containing x must have a component
with a triangle or a path of three edges.

## Realizing choices

Fix U in F containing x. Any inclusion-minimal transversal of B
disjoint from U has size at most two. If it had three distinct
points, each would have a private witness in B. Together with U these
would realize the four singleton traces on those three points and x.

Consequently, if V meets every pair in E missed by U, some row of B is
contained in U ∪ V. Otherwise the support outside U ∪ V would contain a
minimal transversal of B disjoint from U. This would give a pair in E
missed by U and V. This lemma, `FranklLink.Complete.realize`, also holds
when the pairs overlap.

First assume E is a matching. Let M consist of the pairs missed by U. Take V to contain exactly
one chosen endpoint of each pair in M. Disjointness ensures that the
row of B just obtained must contain all of V. Thus U ∪ V belongs to F.
Doing this with the opposite choices and taking the union shows that
the completion of U, formed by adjoining both endpoints of every pair
in M, belongs to F as well.

In fact |M| ≤ 2. Otherwise choose three of its pairs and mark a point
in each. Each of those points is isolated on the three marked points
by a row in B, by choosing that endpoint and the opposite of every
other marked endpoint. Again U supplies the fourth private point x.

## Counting completions

Give each row score equal to the number of pairs in E that it contains
minus the number it misses. Group the rows containing x by their
completion. If that completion contains k full pairs, a row missing t
pairs in the group has score k − 2t. It is recovered from its
completion by deleting the endpoints of its missed pairs. Hence the
number of such rows is at most the binomial coefficient C(k,t).

The completion itself contributes k. The only possible negative
contributions are as follows.

| k | t | Maximum number of rows | Cost per row |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 2 |
| 3 | 2 | 3 | 1 |

Thus the sum of scores among rows through x is nonnegative
(`FranklLink.Link.conditional`). Every row in B meets each pair. For
each pair some row in B contains both its endpoints, since neither
endpoint alone covers B and B is union closed. This pays for the
possible empty row. The score sum over F is nonnegative. For each
pair its contribution to that sum is the sum of its endpoint degrees
minus |F|. This proves the claim.

## A star with any number of leaves

Suppose E consists of the pairs {y,i} for i in a nonempty set L of
leaves. Write A for the rows containing x but missing y. If U in A
misses a leaf, then inserting y in U gives a row. Indeed the
realization lemma with V = {y} gives a row of B contained in U ∪ {y},
and that row must contain y to meet the pair with the missing leaf.
Similarly one can adjoin L to U, by using V = L. One can also adjoin
both y and L.

Choose leaves a,b, allowing equality, to minimize the number of rows in A
missing both. All such rows have the same trace on L. Otherwise some
leaf d would distinguish two of them. One gives the singleton trace
{d} on a,b,d. Inserting y in the other isolates y on a,b,d,y.
By minimality there must be a row in A containing a but omitting b,d,
since otherwise replacing a by d strictly decreases the count. The
symmetric argument isolates b. These four private witnesses are
impossible. This proves the common-trace property, formalized in
`FranklLink.BreadthThree.uniform`.

Now send each row in A missing a into a row containing x,y,b. If it
contains b already, insert y. Otherwise adjoin y and L. The first
images miss a, and the second contain it. In the second case the
common-trace property makes the map injective since it only rewrites
the same positions in every source. Thus among the rows through x, the
number missing y and a is at most the number containing both y and b.
Exchanging a,b gives a second inequality. Adding them shows that the
scores for the two pairs have nonnegative total, with each pair counted
once even if they coincide. As before, the nonempty x-free rows pay
for the possible empty row.

## Two centers and any number of leaves

Suppose E consists of all pairs joining H = {u,v} to L, with H,L
disjoint. Call the points of H centers and the points of L leaves.
Write C for the rows containing x. The realization lemma allows
adjoining H to any row in C missing a leaf. Indeed the realizing row
must contain both centers to meet the pairs with that leaf. Similarly
we may adjoin L to any row in C missing a center.

For each center t, apply the common-trace argument above to the rows
in C missing t. Again we obtain two leaves, with repetition allowed,
such that among rows missing those leaves and t, the trace on L is
fixed. We use two pairs for u and two for v. Write kₜ(U) for the number
of t’s selected leaves occurring in U, counted with multiplicities.
Set r(U) = |U ∩ H|. The total score of the four pairs on U is

    W(U) = 2r(U) + kᵤ(U) + kᵥ(U) − 4.

Within C group rows by their completion U ∪ H. For each center t let
mₜ(U) be 1 if some row in U's group omits t and its two selected leaves,
and 0 otherwise. This flag is constant on a group. For each t, adjoining
L injects all flagged rows into the rows in C containing L. To see that
the image belongs to C, if U misses a center then adjoin L directly.
If it contains both, take a witness row in its group missing t, adjoin L
to the witness and take the union with U. The injection follows because
all flagged rows have the same trace on L.

Each flagged row can therefore draw r(U) units from its image for each
flag. Rows containing L have W(U) = 2r(U), enough for both injections.
It now suffices to prove the adjusted score has nonnegative total. It
is zero on rows containing L, and elsewhere is

    G(U) = W(U) + r(U)(mᵤ(U) + mᵥ(U)).

Only rows missing a center can have negative G. For each center t
missing from a row we have kₜ + mₜ ≥ 1 throughout the group. If a row
with r = 0 exists, its group has kᵤ + kᵥ + mᵤ + mᵥ ≥ 2, so every row
with r ≥ 1 in that group has nonnegative G. If a row with r = 1 has
negative G, the same center is present in all rows of its group.
Consequently at most one row per group can have negative G. In either
case its completion pays the entire loss, since the completion has
adjusted score kᵤ + kᵥ + 2(mᵤ + mᵥ). The combined score on C is
nonnegative. Each pair again has nonnegative total score outside C.

## Disjoint unions of arbitrarily many stars

Suppose E has components that are stars. Write H for their centers,
Lᵢ for the leaves at center i, and C for the rows containing x. For
each i choose a pair of leaves as in the single-star proof. One small
change to that proof suffices. Use the realization lemma to add all
centers of missed stars at once, leaving the leaves unchanged. That
still isolates i in the proof of the common-trace property.

For U in C call i a hole if i and at least one leaf in Lᵢ are missing.
There are at most two holes. Indeed a row of B may be chosen to meet
the set of holes at any prescribed singleton, by choosing that center
and all leaves of each other missed star. The realization lemma gives
the row and the disjointness of stars guarantees these choices are
forced. The breadth bound using x gives the claim. More generally every
choice of center or all leaves on each hole may be adjoined to U to give
another row in C.

Call a hole heavy if both chosen leaves are missing, and light otherwise.
Complete U by adding every missing hole center and all leaves of heavy
holes. This completion belongs to C by taking a union of two allowed
choices. From it and the sets of heavy and light holes, U is recovered.
Indeed the only lost leaf information is on heavy holes, and every such
trace was fixed by the common-trace property.

For each i use the sum of the prizes of the two selected pairs at i.
The following smaller row value suffices.

| State at i | Value |
|---|---:|
| Center present and leaves full | 2 |
| Center present and leaves partial, with a chosen leaf present | 1 |
| Heavy hole | −2 |
| Light hole | −1 |
| All other states | 0 |

Let k and l count the two positive states on a completion. A preimage
with a heavy holes and b light holes has value 2k+l−4a−2b. There are
at most C(k,a)C(l,b) such preimages. Only a+b ≤ 2 occurs. Summing the
negative parts gives at most 2k+l, with one exception. In the case
k=l=a=b=1 only two of the three units of this preimage's loss can be
guaranteed from the completion. The arithmetic proof is the lemma
`FranklLink.StarCount.arithmetic`. It requires checking only 2k+l < 8,
since four times the number of holes bounds the loss.

Here is the missing unit. Let i and j be the heavy and light holes of
this exceptional U. The completion is Z = U ∪ {i,j} ∪ Lᵢ.

* If Z without j belongs to C, its value is 1 and it has a hole. Thus
  it is outside the set of completions and can give its unused unit.
* Otherwise at least one of U ∪ {i} and U ∪ Lᵢ is absent from C. Adding
  j to the absent row gives an allowed intermediate completion V. Its
  only positive contribution comes from the light center j. This unit
  is available since the only possible other preimage is V without j,
  which is absent.

No two exceptional rows need the same unit. The first kind of donor
reveals i and j and hence Z and U. The second kind reveals j. If two
requests on the same V had distinct heavy centers, disjointness of
their stars would imply that their original rows have union equal to
V without j, contradicting its absence. With the same heavy center,
Z and U again coincide. This proves `FranklLink.Paint.conditional` and
hence the half bound.

## Verification

The proof uses the pinned
[Formal Conjectures definition of union closure](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).
This is a restricted research result. The general conjecture remains
open here. No claim of priority or Frontier acceptance is made.
OpenAI GPT-6 developed this proof with Lean, Mathlib, Python and C++.
Additional numerical experiments used NumPy, SciPy and HiGHS.

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. Run these checks from this directory.

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-link.cpp -o /tmp/audit-link
/tmp/audit-link | diff -u audit-link.log -
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-bip.cpp -o /tmp/audit-bip
/tmp/audit-bip | diff -u audit-bip.log -
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-forest.cpp -o /tmp/audit-forest
/tmp/audit-forest | diff -u audit-forest.log -
```

The replay uses Lean 4.33.1 with automatic implicit variables disabled
and warnings treated as errors. All 31 axiom reports are checked
against `propext`, `Classical.choice` and `Quot.sound`.

The independent C++20 audit enumerates all union-closed families with
the empty row and full support on each ground set of size one through
five. Including the empty row leaves the completion classes unchanged
and makes the half bound harder. At five points it checks 1,283,655
matching choices of family and pivot, and 10,861,965 rows through those
pivots. It also checks 2,101,060 pivots with stars of at least two edges,
including the injections for all 7,811,040 minimizing ordered choices
of leaves.

The second C++20 audit fixes the x-free rows to be ∅, H, L and H ∪ L,
then enumerates all nonempty choices for C consistent with union closure
and breadth at most three. With three leaves it checks 450,194 families,
7,391,199 rows through x, and the payments for 975,377 negative rows.

The third audit fixes two stars with one to three leaves each and fixes
the x-free rows to be empty or any union of choices, independently for
each component, of its center, all leaves, or both. For leaf counts
(1,1) and (1,2) it enumerates all nonempty C consistent with union
closure and breadth at most three. For (1,3) and (2,2) it enumerates
the families generated by these x-free rows and one to four additional
rows containing x, subject to the same breadth bound. Across 645,277
families and 10,083,799 rows through x, it checks the extra payments for
151,120 mixed rows, including 112,835 from intermediate completions.

The Lean proof is independent of all three audit outputs.
