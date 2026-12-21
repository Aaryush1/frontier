# Half-frequency from rare generator coverage

`FranklSource.rare_cover_half` gives the exact Frankl conclusion under
the following single condition on a generating subfamily G. For every x
in G, at most 1/600 of the subfamilies of G without x have unions
covering x. The Lean predicate `CoverTest G x` is the integer inequality

    600 · #{Y ⊆ G ∖ {x} | x ⊆ ⋃ Y} ≤ 2^(|G|−1).

There is no separate bound on generator sizes, point multiplicities or
intersections. The condition can hold when no private point exists and
generator intersections are large. For example, take all edges of a
complete graph as the ground set, and take the stars at the vertices as
generators. A star is covered by other stars only when all other stars
are selected. Eleven vertices suffice.

## Comparison of selection probabilities

`GraphBias.lean` proves a finite biased edge-isoperimetric inequality
for any increasing event E on subsets of a finite set. Let q be the
uniform probability of E. Select bits independently with arbitrary
probabilities, requiring every relevant bit's probability to be at most
2^(-u) for u ≥ 1. Then the probability of E is at most q^u.

The proof conditions on one bit. Write a ≤ b for the uniform event
probabilities with the bit absent and present. The induction step for
a relevant bit is

    (1−2^(-u))a^u + 2^(-u)b^u ≤ ((a+b)/2)^u.

Indeed convexity of z ↦ z^u gives (2a)^u + b^u ≤ a^u + (a+b)^u,
since both 2a and b lie between a and a+b and the sums agree. An
irrelevant bit gives a = b and requires no selection bound.

When q ≤ 1/600 and the selection bound is 0 < t ≤ 1/2, use
u = log(t)/log(1/2). Since 1/600 ≤ (1/2)^8, the probability
is at most (1/600)(2t)^8.

## Application to the opposing entropy estimates

Use the notation and estimates of `GraphPredict.md`. If all points are
strictly rare, each nonempty generator x has an intersecting neighbor.
The coverage test ensures x is nonempty. Let y(x) maximize activation
probability among its neighbors and put t = aᵧ = √vₓ. Every generator
relevant to covering x lies among its neighbors, and so has selection
probability at most t.

Condition upon x being omitted. The comparison inequality gives the
following bound on the error probability.

    eₓ ≤ (1−aₓ) (1/600)(2t)^8.

Thus eₓ ≤ 1/600. If aₓ = 1/2 then eₓ ≤ (128/600) vₓ⁴ < 0.22 vₓ⁴.
These are exactly the bounds needed for the two cases in the entropy
comparison. Summing the resulting strict inequalities contradicts the
existence of an all-rare family.

## Reproduction and attribution

Build the dependencies through `GraphPredict` as in `GraphPredict.md`.
Then build `GraphBias` and `GraphCover` in that order in the pinned
Lean environment with the olean directory on `LEAN_PATH`. Each source
ends in axiom audits. The comparison uses standard convexity and the
ideas of biased edge isoperimetry. OpenAI GPT-6 developed the application
and formalization using Lean, Mathlib and Frontier definitions. No
priority claim is made. The unrestricted conjecture is still open in
this work.
