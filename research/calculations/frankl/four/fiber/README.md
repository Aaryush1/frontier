# The four-coordinate fibre inequality

The statement in `FiberScore.lean` is `FranklFiber.score_nonpos`. It bounds the sum of the local price balance and the linear adjustment by zero for every family satisfying `FranklFiber.Valid`. The ambient type is arbitrary and only the generator `x` has to have cardinality four. This is a local lemma, with no global generation or rarity hypothesis.

## Coefficients

The table gives the numerators at denominator 240. Every subordinate has coefficient zero. The designated guard of a shared subordinate gets the same coefficient as other heavy points. These are coefficients of the adjustment, distinct from the point prices.

| Subordinate | Number of light points | Each light | Each heavy |
|---|---:|---:|---:|
| None | 1 | 10 | 30 |
| None | 2 | 0 | 45 |
| None | 3 | 45 | 0 |
| None | 4 | 30 | 0 |
| Private | 1 to 3 | 0 | 0 |
| Shared | 1 | 0 | 45 |
| Shared | 2 | 0 | 90 |

The two shared rows simplify the original linear program's rational solution. The guard must belong to every trace containing its subordinate.

## Proof structure

For a point p let m(p) count traces omitting it. The insert and erase maps bijectively pair toggles, so the unavailable count minus the locked count is 2m(p) − |F|. Every light nonroot can be added freely. Each root contributes exactly its top toggle when present.

If there is a root and at least one proper trace, proper traces are closed under union. Their greatest element omits precisely the roots. A trace missing just p therefore occurs exactly when p is the sole root. Write Q for the lost points other than roots. Fixing membership on W ⊆ Q leaves at most 2^(|Q|−|W|) proper traces by injectivity on the remaining coordinates. This gives lower bounds on omissions of variable lights and upper bounds on omissions of variable heavy points. For the collective bound, the greatest proper trace omits none of W. Every other trace misses at most |W|−1 of them, plus one only if it omits all of W. If a guard is omitted, its subordinate must be omitted as well, giving a bound with two coordinates fixed. These estimates reduce the inequality to 511 aggregate integer cases in `FiberNumbers.lean`. The tests use Lean's kernel reduction after clearing denominators.

Without roots, each row's light penalty is 180 units per light omission, except for a single-point omission that toggles to the top. The per-row certificate in `FiberZero.lean` covers 81 cases. Positive contributions can come from the light set itself and, in the one-light ordinary case, from pairs through the light. There are at most three such pairs. If there are at least two, their union gives a compensating triple. The top pays the remaining cost. A fibre containing only the top is handled directly.

See [the full proof](../README.md#reproduction) to reproduce the calculation.
