# Frankl's conjecture for families with a dense link

Let F be a finite union-closed family of join breadth at most three.
This means no four points realize all four singleton traces. At a pivot
x let B consist of the nonempty rows missing x. Suppose that every
transversal of B of size at most two is a pair. Form the graph G whose
edges are precisely these pairs, with no isolated vertices.

The following are sufficient for some point to occur in at least half
the rows of F. Either condition on G suffices at one pivot.

1. G has a clique of size at least three that meets every edge.
   This is `FranklLink.Dense.Pairs.split_half`. The number of vertices
   outside the clique is unrestricted.
2. G has n vertices, independence number at most a, and
   **⌊n/a⌋(n − 2a) ≥ C(a+3,4)** with a positive.
   This is `FranklLink.Dense.Pairs.dense_half` with d = ⌊n/a⌋.
   Here C denotes the binomial coefficient.

| a | Smallest sufficient n |
|---:|---:|
| 1 | 3 |
| 2 | 6 |
| 3 | 11 |
| 4 | 17 |
| 5 | 25 |
| 6 | 36 |

Both statements concern a local graph at the pivot. The full support,
the size of F and the sizes of its rows are unrestricted. The general
conjecture remains open here.

## A sharp count for small rows

For any breadth-three family A of rows of size at most t, even without
union closure, `FranklLink.Dense.small` proves

    |A| ≤ C(t+3,3).

The count is sharp. Use three disjoint chains of t points and take
unions of prefixes whose three lengths sum to at most t. Four private
points would include two comparable points on one chain.

This count is a case of the skew Bollobás set-pairs inequality. For each
row U choose a minimal set P outside U that meets every row not contained
in U. Each point of P has a private witness, so |P| ≤ 3. Give all points
distinct nonzero rational labels λ. Associate to U the polynomial

    X₃^(t−|U|) ∏_{i∈U} (X₀ + λᵢ X₁ + λᵢ² X₂ + λᵢ³ X₃).

Evaluate at the coefficients of the monic cubic with roots the labels
of P, padded by zeros. The value for U is nonzero, and the values for
all rows not contained in U vanish. In a linear relation, choose a row
of least size with nonzero coefficient. This evaluation gives a
contradiction. The dimension of homogeneous degree t polynomials in
four variables is C(t+3,3).

## The general criterion

Fix a vertex cover T of G of size k. Take J ⊆ T such that deleting any
one point of J from T still leaves a vertex cover. Suppose B consists
of rows missing at most a points of T, with a positive. Put

    d = max(1, ⌊|J|/a⌋).

The argument works whenever d(k − 2a) ≥ C(a+3,4). This gives the first
theorem by taking T to be the clique, J empty and a = 1. For the second,
take J = T to be the full vertex set. Every row in B misses only an
independent set. Some row of B contains T, since each edge is met at
each of its endpoints by some rows of B and B is union closed.

Consider a row U containing x. Any minimal transversal of B disjoint
from U has size at most two. Three private witnesses together with U
would otherwise give four singleton traces, using x as the fourth
point. Thus some row of B lies inside U ∪ T. Otherwise the support
outside U ∪ T would contain such a minimal transversal, giving a pair
of G missed by T. This is the realization lemma from the companion
disjoint-star proof.

Group rows containing x by their fixed exterior part outside T. A row
with at most t points in T has at most C(t+3,3) possibilities per
group, by applying the polynomial count to the traces of all such
rows. Summing these counts for 0 ≤ t < a bounds the total deficit
below a per group by C(a+3,4).

If U contributes a positive deficit, its union with the row of B
obtained above is in the same group and has at least k − a points of T.
For each j in J missing from U, repeat the construction with T without
j. This gives a row with at least k − a points of T and missing j.
Since one such row misses at most a points of J, there are at least d
such rows in all. Each pays at least k − 2a in surplus. The assumed
inequality pays the entire deficit.

Finally let b count the rows in B and c count those through x. If x is
rare then c ≤ b, allowing for one empty row. The incidences on T number
strictly more than

    b(k − a) + ca ≥ k(b+c)/2,

where strictness uses the row in B containing T. If every point were
rare the number would be at most k(b+c)/2. This proves the claim.

## Verification

OpenAI GPT-6 developed this research result using Lean, Mathlib,
Python and C++/g++. Other exploratory computations used NumPy, SciPy
and HiGHS. It uses the
[pinned Formal Conjectures definition of union closure](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).
No claim of priority or Frontier acceptance is made.

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. Run these checks from this directory.

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-dense.cpp -o /tmp/audit-dense
/tmp/audit-dense | diff -u audit-dense.log -
```

The replay uses Lean 4.33.1 with automatic implicit variables disabled
and warnings treated as errors. It checks all 10 axiom reports against
`propext`, `Classical.choice` and `Quot.sound`.

The supplemental C++20 test covers all unlabeled eligible graphs with
three through six nonisolated vertices. It fixes B as the union closure
of all minimal vertex covers and adjoins the empty row. It then generates
the families obtained by adding one or two arbitrary rows through x and
closing under union, retaining just those of breadth at most three.
It checks 112,443 families across 74 graph types and verifies the counts
and payments for 487,195 exterior classes over all 213,802 applicable
choices of family and criterion. The Lean proof is independent of
this test.
