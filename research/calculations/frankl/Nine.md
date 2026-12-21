# Frankl's conjecture for at most nine incidence columns

`FranklDensity.lean` is a standalone proof with the pinned public
`FormalConjectures.Wikipedia.UnionClosed` import. It includes the earlier
entropy, density and 50-member proofs. The theorem
`FranklTrace.union_closed_nine` assumes at most nine distinct nonzero
incidence columns, allowing arbitrarily many equivalent or unused points.
The corollary `FranklTrace.ground_nine` assumes at most nine ground points.
Both conclusions exactly match the general conjecture. The unrestricted
case remains open.

See the [reproduction instructions](README.md#reproduction) and [axiom reports](checked.txt).

## Proof sketch

After adjoining the empty set and collapsing equivalent columns, suppose
every point belongs to strictly fewer than half the members. Write m for
the row count and d for the number of columns. The earlier 50-member
argument gives m ≥ 50. For d ≤ 8, the residual incidence budget forces a
triple S. Weight each point inside S by three and each remaining point by
one. Group the members by their exterior part D outside S. Summing the
resulting lower bounds gives at least 7m−5 weighted incidences, exceeding
the upper bound 7m−7.

For d = 9, use a general rank inequality for any union-closed family
containing the empty set in an n-point ground set. Let fᵢ count its
i-element members. Whenever k ≤ r,

    fₖ binom(n−k,r−k) ≤ binom(n,r) binom(r−1,k)
                       + fᵣ [binom(r,k)−binom(r−1,k)].

A missing r-set contains at most binom(r−1,k) rank-k members because
their union is a proper subset. Count incidences with r-sets. Setting
k=4, r=6 gives f₄ ≤ 42+f₆ when d=9. Without triples, every one of the
ten canonical members has size at least seven. Indeed every point is
absent from at least 26 members, but only 22 subsets of a six-set have
size at least four. Counting incidences now contradicts the rank bound.

For a triple S, group by exterior part D as before. A member with trace
T on S contributes 6|D|+28|T|−60 to the score. Rarity bounds the total
by −60. Write H for the family of members disjoint from S, C for its
union, c=|C|, t for the number of triples in H and L for the number of
five-sets in H. We know 4 ≤ c ≤ 6. Every exterior part admits all three
triple points together. Above C the full cube of traces occurs. Comparing
the singleton and pair traces at each part gives the following lower
bound on the total score.

    −36 − 14t + 22L + 60 + (48 if c=4, 74 if c=5, 84 if c=6).

Only the empty part and triples in H can have negative scores. Apply the
rank inequality to H within the six exterior points with k=3, r=5.
It gives 3t ≤ 24 + 6L. Since L ≤ 6 and L=0 if c=4, the score lower
bound contradicts the upper bound in all cases.

## Context

The bounded-ground result is a known special case of Frankl's conjecture.
There is no priority or record claim. For attribution to Falgas-Ravry,
Gilmer, Sawin, Boppana and Long Mathematics, see the 50-member
proof notes in `../small/README.md`. In particular the full cube over C
and the fibre counting use ideas from the public Long Mathematics draft
[Which points can occur outside the support of a triple’s disjoint members?](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/feedback/triple-support.md).
