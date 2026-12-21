# Frankl’s conjecture from a matching of transversals

Let F be a finite union-closed family of join breadth at most three.
This means there are no four points on which the family realizes all
four singleton traces. Choose a point x and form B from the nonempty
rows omitting x. Suppose the transversals of B of size at most two
form a nonempty collection E of pairwise disjoint two-element sets.
Then **some point occurs in at least half the rows of F**.

The standalone Lean theorem is `FranklLink.half`. The sizes of the
rows, the support, E and the family are unbounded. Equivalently, to
pass this test a counterexample of breadth at most three with no
two-point transversal of its nonempty rows must have the following
property. For every x in a three-point transversal, two distinct
three-point transversals containing x must share a second point.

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

Let M consist of the pairs in E missed by U. Take V to contain exactly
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

## Verification

The proof uses the pinned
[Formal Conjectures definition of union closure](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).
This is a restricted research result. The general conjecture remains
open here. No claim of priority or Frontier acceptance is made.
OpenAI GPT-6 developed this proof with Lean, Mathlib, Python and C++.
Additional numerical experiments used NumPy, SciPy and HiGHS.

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. From this directory run

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-link.cpp -o /tmp/audit-link
/tmp/audit-link | diff -u audit-link.log -
```

The replay uses Lean 4.33.1 with automatic implicit variables disabled
and warnings treated as errors. All eight axiom reports are checked
against `propext`, `Classical.choice` and `Quot.sound`.

The independent C++20 audit enumerates all union-closed families with
the empty row and full support on each ground set of size one through
five. Including the empty row leaves the completion classes unchanged
and makes the half bound harder. At five points it checks 1,283,655
valid choices of family and pivot, and 10,861,965 rows through those
pivots. The Lean proof does not use the audit output.
