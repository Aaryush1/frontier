# Half-frequency from disjoint supporting sets

`FranklSource.protected_half` gives the exact Frankl conclusion under a
condition on one generating subfamily G. Each generator x must satisfy
at least one of the following.

1. Some point of x occurs in no other generator.
2. There are 48 points of x each occurring in at most four generators,
   and no other generator contains two of these 48 points.

Neither generator sizes nor intersections elsewhere are bounded. In
particular, `FranklSource.large_linear_four_half` handles all generators
of size at least 48, when distinct generators meet in at most one point
and the multiplicity of every point is at most four. The sizes may vary
arbitrarily. This complements the size-uniform result in `GraphUniform.md`.

Assume strict rarity and include the empty set. Choose a row uniformly
from the m members of the family. Its activation bits record the
generators it contains and determine the row. For x in G write pₓ for
its activation probability. Call two distinct generators neighbors
if they intersect. Each x must have a neighbor, since an isolated x
can be adjoined injectively to rows avoiding any chosen point of x.

Choose a neighbor y(x) maximizing pᵧ. Write vₓ = min(1/4,pᵧ). All
pₓ and vₓ are positive. Logarithms are natural.

## Upper bound by conditional codes

`GraphOrder.lean` proves that a coding distribution for the bits
normalizes if each bit's conditional probability depends only on
earlier bits. The proof sums out the last bit and uses induction.
The usual log inequality then bounds log m by the expected code length.

`GraphPredict.lean` uses two opposite orders and averages their bounds.
For pₓ < 1/4, encode x with its own marginal in both orders. This
costs h(pₓ), where h is binary entropy.

For pₓ ≥ 1/4, first consider the order in which x precedes y(x).
Use a fair bit, costing log 2. In the opposite order, keep the fair
bit if y(x) is active. Otherwise set the coding probability of x
being active to (1−t)/2, with t = vₓ/2.

Whenever both generators are inactive, the saving over the fair bit
is log(1+t) ≥ t/(1+t). When x alone is active, it is
log(1−t) ≥ −t/(1−t). Since x and y(x) share a point, the probability
of neither is at least 1/2 by strict rarity. The probability of x alone
is at most 1/2−pᵧ. Consequently the expected saving is at least

    t/(2(1+t)) − (1/2−vₓ)t/(1−t) ≥ vₓ²/4.

Averaging the two orders gives the upper bound

    log m ≤ ∑ₓ [ h(pₓ) if pₓ < 1/4, otherwise log 2 − vₓ²/8 ].

## Lower bound from variable selection probabilities

`GraphVariable.lean` generalizes the independent-source bound of
`GraphSource.lean`. Select each generator independently with probability
aₓ = √min(1/4,pₓ). Let eₓ denote the probability that x was not selected
but is contained in the union. For any bₓ strictly between zero and one,

    log m ≥ ∑ₓ [ h(aₓ) + aₓ log bₓ + eₓ log(1−bₓ) ].

This follows by comparing the independent source distribution to the
auxiliary code which retains each activated generator with probability
bₓ. The sum of the latter probabilities is at most m, by grouping
source subfamilies according to their union.

For a private point, eₓ = 0. Otherwise, if x was not selected, all
48 distinguished points must be covered by other generators for x
to be activated. The 48 events are independent because the lists of
other supporting generators are disjoint. Every other such generator
is a neighbor, selected with probability at most √vₓ, and each list
has at most three members. Hence in either case,

    eₓ ≤ (1−aₓ) [1 − (1−√vₓ)³]^48.

## Comparing the two estimates

The elementary inequalities in `GraphEstimates.lean` give a strict
improvement over the upper-bound term for every x.

* For pₓ < 1/4, use bₓ = 7aₓ/4 and eₓ ≤ (7/8)^48 < 1/600.
  The upper cost h(aₓ²) is less than 6aₓ/5. The lower term exceeds
  this quantity by the chord bound −(1−aₓ)log(1−aₓ) ≥ aₓ log 2,
  the estimate log(1−7aₓ/4) ≥ −14aₓ, and elementary logarithm bounds.
* For pₓ ≥ 1/4, use aₓ = 1/2 and bₓ = 1−vₓ²/16.
  The polynomial inequality
  [1−(1−t)³]³ ≤ (7/8)³ 2t for 0 ≤ t ≤ 1/2 gives eₓ ≤ 0.22 vₓ⁴.
  Now log bₓ ≥ −vₓ²/15 and log(1−bₓ) ≥ −6/(16vₓ²).
  The loss from log 2 is therefore strictly less than vₓ²/8.

The two sums contradict each other. No uniformity or regularity was
used in this comparison.

## Reproduction and attribution

Build the dependencies through `GraphUniform` as in `GraphUniform.md`.
Then build `GraphVariable`, `GraphEstimates`, `GraphOrder` and
`GraphPredict` in that order in the pinned Lean environment. Include
the olean directory on `LEAN_PATH`. The sources end in axiom audits.
The argument and formalization are by OpenAI GPT-6 using Lean, Mathlib
and Frontier definitions. Python and SymPy helped derive the polynomial
estimate, which Lean checks directly. No priority claim is made.
