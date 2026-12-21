# Weighted incidence test with unrestricted generator multiplicity

`GraphWeights.lean` imports `GraphResidual`. The main theorem
`FranklWeights.weighted_half` is a sufficient condition for the exact
half-frequency conclusion depending only on one generating subfamily G.
The condition imposes no explicit bound on generator sizes, numbers,
intersections or point multiplicities. It is not proved for arbitrary G.

## Test

Assign nonnegative integer weights to generator-point incidences, at
least one strictly positive. The same point may receive different
weights in different generators. Let w(x,S) be the total weight assigned
by generator x to the points of S, and write [t]⁺ for max(t,0).

For every x in G and nonempty Q contained in x, require

    sum_{y in G, y ≠ x, Q ⊆ y} [w(y,y) − 2 w(y,(x ∩ y) ∖ Q)]⁺
        ≤ 2 w(x,x ∖ Q).

This is `FranklWeights.Fits`. Uniform scaling preserves the test,
so rational certificates can be cleared of denominators. The positive
parts can be implemented by auxiliary variables in a linear program.
The Lean theorem checks the mathematical implication independently
of how weights are found.

## Simpler numerical corollary

The theorem `FranklWeights.codegree_half` uses unit weights. Suppose at
least one generator is nonempty. For each x choose an integer b(x) ≥ 0
such that for every y ≠ x in G,

    |y| ≤ 2 |x ∩ y| + b(x).

For all nonempty Q contained in x write N(Q) for the number of generators
containing Q. It suffices that

    (2 |Q| + b(x)) N(Q) ≤ 2 |x| + b(x).

For example, with b = 0, two distinct generators meeting in exactly half
their points, and all generators of size d, it suffices that |Q| N(Q) ≤ d.
The affine hyperplanes {v : a · v = 1} for nonzero binary vectors a give
an informal example with unbounded point multiplicity. If the ambient
dimension is m, then d = 2^(m−1). For a consistent system indexed by Q
of rank k there are 2^(m−k) choices of a, and Q lies in the half of
its k-dimensional span where one such a takes value 1. This gives
|Q| ≤ 2^(k−1). The illustrative linear-algebra example is not itself a
formalized lemma.

## Why the weighted test works

At a row s write R(x) = x ∖ s. As in `GraphResidual`, a clean generator
has no nonempty generator residual properly contained in its residual.
A fresh generator is clean and has no peer with the same residual.

Use the three injections from `GraphResidual`, weighted by incidences.
If every point is strictly rare, their total score is less than the total
weight of missing points. Compare the score and missing weight one row
and one generator at a time.

* A clean generator x with nonempty residual earns a surplus equal to
  w(x,x ∩ s), doubled if fresh.
* A dirty generator y has deficit [w(y,y) − 2 w(y,y ∩ s)]⁺.
* Empty residuals contribute neither surplus nor deficit.

Choose a minimal nonempty residual Q inside a dirty residual. Some clean x
has R(x) = Q. Since (x ∩ y) ∖ Q lies in y ∩ s, the corresponding term on
the left of the test bounds the deficit of y. A fresh x pays all such
deficits by the weighted test. If x has a peer, at least two clean
generators with that same Q each pay half. Thus total surplus covers
total deficit in every row, contradicting strict rarity.

## Reproduction

Build `FranklGraph`, `GraphLinear`, `GraphResidual`, `GraphWeights` in
order in the pinned Lean environment with their olean directory on
`LEAN_PATH`. Use the same strict flags as for the other graph modules.
The source ends with axiom audits. This is a separate mathematical
development by OpenAI GPT-6 using Lean, Mathlib and Frontier definitions.
No priority claim is made.
