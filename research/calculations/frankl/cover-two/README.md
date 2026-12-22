# Frankl's conjecture when one link has a two-point vertex cover

Take a finite union-closed family F of join breadth at most three.
Thus no four points realize all four singleton traces. Fix a point x,
and let B consist of the nonempty rows of F missing x. Suppose the
transversals of B of size at most two form a nonempty graph G, with
every edge a pair. In particular no single point hits all of B.

**Theorem.** If two points together meet every edge of G then some
point belongs to at least half the rows of F.
The Lean theorem is `FranklLink.Arc.cover_two_half`. The size of F,
the size of its support and the degrees in G are unrestricted. The
two points may be adjacent and may have common neighbors. Examples
include any triangle, a three-edge path and any complete bipartite
graph with one part of size two.

In particular, any counterexample of breadth at most three must
avoid this condition at every pivot x. In a counterexample with no
two-point transversal for the nonempty rows of F, take x in any
three-point transversal. The other two points form an edge of G,
and no singleton covers B. So at every such x the graph of pairs
completing x to a transversal must have vertex cover number at least
three. This leaves open the unrestricted conjecture.

## Proof

Let C be the rows containing x. Give a row U the score

    1[a ∈ U] + 1[b ∈ U] − 1

for edge {a,b}. Every row of B has nonnegative score. Since neither
endpoint hits all of B, some rows contain each endpoint and their
union in B has score one. This also pays for a possible empty row of
F. It suffices to choose a nonempty multiset of edges for which the
total score over C is nonnegative.

For U in C, if V meets every edge disjoint from U then some row of B
lies inside U ∪ V. Otherwise a minimal transversal of B exists outside
U ∪ V. Its size is at most two. Indeed, three private witnesses for
three of its points, together with U at x, would give four singleton
traces. That transversal would be a missed edge. This is the realization
lemma `FranklLink.Complete.realize`.

Let u,v be the centers of our cover. Write L and K for the neighbors
of u and v, respectively, excluding both centers. If one center meets
all edges use the earlier single-star theorem, included in this file.
Otherwise L and K are both nonempty.

Select two marks in L, with repetition allowed, minimizing the number
of rows in C missing u and both marks. All those rows contain the same
subset of L. Indeed, suppose one contains a point d of L and another
does not. Replacing either mark by d must recover a row with just the
replaced mark among the three. Thus the marks must be distinct and
we have private witnesses for both marks and d, all lacking u. Apply
realization to the row lacking all three with V = {u,v}. The row of
B obtained must contain u, since it misses d, and misses all three.
This gives a fourth singleton trace. Select two marks in K in the same
way and use the four corresponding edges, counting repetitions.

### Accounting on the four possible center masks

Group the rows of C by Q, their trace off u and v. Let o,i,j,p be
the indicators that a row in this group has center mask ∅, {u}, {v},
{u,v}, respectively. Let s,t count the selected marks present in Q
from L,K, with repetitions. Put a = 1[L ⊈ Q], b = 1[K ⊈ Q]. Write

    m = 2o + i + j
    W = (s+t)(o+i+j+p) − 2m.

W is the score of the group. If a = b = 1 then p = 1, using realization
with V = {u,v}. If a = 1 and b = 0 we may adjoin u, giving o ≤ i and
j ≤ p. The reverse direction holds with u,v interchanged.

Say the first side is flagged if s = 0 and o+j > 0. Write f for this
condition and g for the reverse. On f the map Q ↦ Q ∪ L is injective
by the fixed trace property of the marks. Its image occurs in C with
a mask lacking u. To see this, apply realization with V = L ∪ {v} to a
row lacking u. The result lacks u and therefore contains all of L.
Take the union with the starting row. On f and g together, the map
Q ↦ Q ∪ L ∪ K is likewise injective, and its image occurs by union
closure. For any Q ⊆ Q′ the union of rows in the two groups stays in
the latter, giving

    p ≤ p′,    o′ = 1 implies i ≤ i′ and j ≤ j′,    i j′ ≤ p′.

Here is the payment rule for the first side. Apply it again with sides
reversed, interchanging i with j, s with t, a with b, and f with g.
Let w mean both marks in K lie outside L. At Q ∪ L, the second mark
count is unchanged if w holds, and at least one otherwise.

The demand D from Q ∪ L and demand R from Q ∪ L ∪ K are both zero
unless f holds. When f holds use

| Condition | D | R |
|---|---:|---:|
| t = 2 | 2o(1−b) | 0 |
| t = 1 | m | 0 |
| t = 0 and g fails | 2 | 0 |
| t = 0 and g and w | 2 | max(0,m−2) |
| t = 0 and g and w fails | m | 0 |

The capacities H and J available at a target Q for the two kinds of
demand are zero when a = 1. When a = 0 put

    h = 2i if p = 0, otherwise 2+i+j if o = 1, otherwise 4j.

| Condition | H | J |
|---|---:|---:|
| b = 1 and t = 0 | 2pj | 0 |
| b = 1 and t > 0 | h | 0 |
| b = 0 and w fails | h | 0 |
| b = 0 and w and o = 1 | 2i | p(i+j) |
| b = 0 and w and o = 0 | 2pj | 2p |

The finite inequalities in `Arc.Cell.local_bound`, `single_le` and
`joint_le` show that W plus the demands from both sides covers both
sides' capacities, and each positive demand is bounded by its
corresponding capacity at the image group. The injectivity above
allows summation. Total demand is at most total capacity, so the
total score is nonnegative. Thus at least one of the endpoints of
the four chosen edges occurs in at least half the rows of F.

## Verification

OpenAI GPT-6 developed this result using Lean, Mathlib, Python and
C++/g++. Exploratory computations also used NumPy, SciPy and HiGHS.
The file incorporates our previous matching and star proofs and
imports the [pinned Formal Conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).
No claim of priority or Frontier acceptance is made.

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. Run from this directory.

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
python3 audit-rules.py | diff -u audit-rules.log -
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-cover.cpp -o /tmp/audit-cover-two
/tmp/audit-cover-two | diff -u audit-cover.log -
```

The replay uses Lean 4.33.1 with automatic implicit variables disabled
and warnings treated as errors. The audit checks all 26 axiom reports
against `propext`, `Classical.choice` and `Quot.sound`.

The independent Python test checks 142 possible local states, including
some not realized by families, with 568 local tests, 216 positive
single transfers and 17 positive joint transfers. The supplemental
C++20 test uses all 35 unlabeled eligible graphs with two through six
nonisolated vertices. For each it takes B generated by the minimal
vertex covers under union, adds the empty row and one or two arbitrary
rows through x, and closes under union. After deduplicating families separately for
each graph and filtering for breadth at most three, it tests 34,361
families. For the 39,188 nondegenerate choices of family and cover,
it tests marker choice, injectivity, mask conditions and score over
156,079 exterior traces. These finite tests are independent of the
Lean proof.
