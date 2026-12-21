# A strict 801/2000 frequency bound and exact half-frequency cases

The target in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean)
is the unrestricted **1/2** statement. It remains open in this work.
These partial results do not constitute a Frontier verdict. The bundle
contains local Lean proofs, a deterministic patch for a pinned third-party
Lean project, and a compact numerical witness.

## Results

Let A be a finite union-closed family of distinct finite sets that contains
a nonempty set. The ground type can be infinite.

* `Frankl4005.frequency_nat` in [Improved.lean](Improved.lean) gives a point x
  with `4005 * |A| < 10000 * |{S in A | x in S}|`.
* `Frankl4005.weighted_frequency` gives the same strict frequency threshold
  for any probability distribution on A that is nondecreasing under inclusion.
  The weights need not all be positive.
* `Frankl4005.frequency_rational` in [FrontierForm.lean](FrontierForm.lean)
  uses the definition and hypotheses from Formal Conjectures. The conclusion
  uses 801/2000 in place of 1/2. Its non-strict form covers the empty family.
* `FranklMask.posteriorGrowthTight` in [DensityResult.lean](DensityResult.lean)
  applies even when B is an arbitrary nonempty family whose pair unions all
  lie in A. If every point has frequency at most p in B, where
  0 ≤ p ≤ 801/2000, write a = (1−801/2000)/(1−p). Then
  **7 log |B| ≤ (2+5a) log |A|**. In this result A need not itself be closed.

For the last two results let m = |A ∪ {∅}| and let d be the number of
distinct nonzero incidence columns. Columns that agree on every row count
once. Frequencies in the conclusion are measured on the original A.

* `Frankl4005.counterexample_size` proves that every violation of 1/2 with
  log m ≥ 18/ε and ε > 0 satisfies
  **m − 1 ≥ (1199/199 − ε)d**, where 1199/199 is about 6.0251.
* `Frankl4005.half_by_columns` proves 1/2 when both conditions
  in any line of the following table are met.
  The empty case also follows directly from the statement of the problem.
  The case with upper ratio 6 has its own theorem `Frankl4005.six_columns`.

| Minimum m | Maximum (m−1)/d |
| ---: | ---: |
| 10^4 | 5 |
| 10^5 | 5.25 |
| 10^7 | 5.5 |
| 10^13 | 5.75 |
| 10^27 | 5.9 |
| 10^45 | 5.95 |
| 10^96 | 5.99 |
| 10^134 | 6 |
| 10^167 | 6.005 |

### A correction depending on family size

Let m count the empty set once as above. All conclusions concern
frequencies measured in the original family. With L = log m ≥ 100 and
natural logs, [MarginRate.lean](MarginRate.lean) proves that some point has
frequency strictly above

    c + c (g(c)−c)/(1−c) · log(L)/L,
    c = 0.4005,   g(x) = (12x−5x²)/7.

The coefficient is about 0.1145716071. This strengthens the coefficient
0.04 in [ClipRate.lean](ClipRate.lean). The correction tends to zero.
The unrestricted numerical bound here remains below the stronger
reported uniform bounds discussed under context and provenance.

### Bounded-size estimates from constrained entropy maximization

[MarginLarge.lean](MarginLarge.lean) and [MarginSmall.lean](MarginSmall.lean)
prove **67 strict lower bounds**. Selected values are below. For example,
`FranklPoint.margin_above_4050` establishes more than 40.5% through
8.4 × 10^55 rows including the empty row. The frequencies refer to the
family before adjoining that row.

| Lower bound | Maximum m | Lower bound | Maximum m |
| ---: | ---: | ---: | ---: |
| 0.4006 | 14 × 10^4818 | 0.4100 | 44 × 10^19 |
| 0.4007 | 29 × 10^2212 | 0.4110 | 54 × 10^16 |
| 0.4008 | 27 × 10^1399 | 0.4120 | 44 × 10^14 |
| 0.4009 | 43 × 10^1007 | 0.4125 | 40 × 10^13 |
| 0.4010 | 46 × 10^780 | 0.4130 | 70 × 10^12 |
| 0.4015 | 39 × 10^348 | 0.4140 | 23 × 10^11 |
| 0.4020 | 15 × 10^215 | 0.4150 | 11 × 10^10 |
| 0.4025 | 19 × 10^152 | 0.4160 | 92 × 10^8 |
| 0.4030 | 31 × 10^115 | 0.4170 | 10 × 10^8 |
| 0.4035 | 10 × 10^92 | 0.4180 | 16 × 10^7 |
| 0.4040 | 63 × 10^75 | 0.4190 | 31 × 10^6 |
| 0.40421 | 35 × 10^70 | 0.4200 | 7,500,000 |
| 0.40425 | 31 × 10^69 | 0.4210 | 2,100,000 |
| 0.4045 | 53 × 10^63 | 0.4220 | 680,000 |
| 0.4050 | 84 × 10^54 | 0.4230 | 270,000 |
| 0.4055 | 18 × 10^47 | 0.4240 | 110,000 |
| 0.4060 | 77 × 10^41 | 0.4250 | 51,000 |
| 0.4065 | 19 × 10^37 | 0.4260 | 26,000 |
| 0.4070 | 46 × 10^33 | 0.4270 | 14,000 |
| 0.4075 | 11 × 10^30 | 0.4280 | 8,200 |
| 0.4080 | 44 × 10^27 | 0.4290 | 4,900 |
| 0.4085 | 12 × 10^25 | 0.4300 | 3,000 |
| 0.4090 | 11 × 10^23 | 0.4350 | 530 |
| 0.4095 | 13 × 10^21 | 0.4400 | 160 |

The files below retain the earlier intermediate results and alternative
proofs.

### Bounded-size estimates from fractional deletion

[DeleteFrequency.lean](DeleteFrequency.lean) and
[DeleteThresholds.lean](DeleteThresholds.lean) give earlier estimates
for the indicated thresholds. For example
`FranklPoint.delete_above_4050` proves **more than 40.5% through
1.4 × 10^32 rows**. Each bound is strict. The family size m counts the
empty row once, and frequencies are measured before adjoining that row.

| Lower bound | Maximum m | Lower bound | Maximum m |
| ---: | ---: | ---: | ---: |
| 0.4009 | 27 × 10^628 | 0.40575 | 85 × 10^24 |
| 0.4010 | 31 × 10^484 | 0.4060 | 17 × 10^23 |
| 0.4015 | 10^210 | 0.40625 | 53 × 10^21 |
| 0.4020 | 4 × 10^127 | 0.4065 | 97 × 10^19 |
| 0.4025 | 19 × 10^88 | 0.40675 | 47 × 10^18 |
| 0.4030 | 36 × 10^66 | 0.4070 | 15 × 10^17 |
| 0.4035 | 51 × 10^52 | 0.40725 | 11 × 10^16 |
| 0.4040 | 17 × 10^43 | 0.4075 | 24 × 10^14 |
| 0.40421 | 12 × 10^40 | 0.40775 | 24 × 10^13 |
| 0.40425 | 36 × 10^39 | 0.4080 | 28 × 10^12 |
| 0.4043 | 76 × 10^38 | 0.40825 | 29 × 10^10 |
| 0.4045 | 22 × 10^36 | 0.4085 | 43 × 10^9 |
| 0.40475 | 4 × 10^34 | 0.40875 | 71 × 10^8 |
| 0.4050 | 14 × 10^31 | 0.4090 | 12 × 10^8 |
| 0.40525 | 10^30 | 0.40925 | 36 × 10^6 |
| 0.4055 | 58 × 10^26 | 0.4095 | 77 × 10^5 |

### Bounded-size estimates from clipping

[ClipFinite.lean](ClipFinite.lean) and [ClipThresholds.lean](ClipThresholds.lean)
use the average posterior output distribution to obtain strict lower
bounds stronger than the two-point calculations below. The result
`FranklPoint.clip_above_4050`, for example, proves more than 40.5% through
six quadrillion rows, counting the empty row once.

| Lower bound | Maximum m | Lower bound | Maximum m |
| ---: | ---: | ---: | ---: |
| 0.4009 | 6 × 10^438 | 0.40525 | 35 × 10^13 |
| 0.4010 | 38 × 10^332 | 0.4055 | 26 × 10^12 |
| 0.4015 | 13 × 10^133 | 0.40575 | 25 × 10^11 |
| 0.4020 | 24 × 10^75 | 0.4060 | 3 × 10^11 |
| 0.4025 | 32 × 10^50 | 0.40625 | 42 × 10^9 |
| 0.4030 | 37 × 10^36 | 0.4065 | 69 × 10^8 |
| 0.4035 | 18 × 10^27 | 0.40675 | 13 × 10^8 |
| 0.4040 | 32 × 10^21 | 0.4070 | 43 × 10^7 |
| 0.40421 | 61 × 10^19 | 0.4075 | 7 × 10^7 |
| 0.40425 | 3 × 10^20 | 0.4080 | 14 × 10^6 |
| 0.4043 | 13 × 10^19 | 0.4085 | 34 × 10^5 |
| 0.4045 | 5 × 10^18 | 0.4090 | 970000 |
| 0.40475 | 14 × 10^16 | 0.4095 | 320000 |
| 0.4050 | 6 × 10^15 | 0.4100 | 114000 |

### Two-point estimates for bounded families

[TwoFinite.lean](TwoFinite.lean) gives a test for a proposed d ≥ 0.4005
and below 1/2. [TwoThresholds.lean](TwoThresholds.lean) proves 32 instances.
Here m again counts the empty set once, and **all** quoted lower bounds
are strict and concern the original family. For example
`FranklPoint.two_above_4045` gives more than 40.45% through 100 million
rows. These are unconditional for families in the specified size range.
The one-point version is in [PointFinite.lean](PointFinite.lean) with
earlier, smaller thresholds in [PointThresholds.lean](PointThresholds.lean).

| Lower bound | Maximum m | Lower bound | Maximum m |
| ---: | ---: | ---: | ---: |
| 0.4006 | 2 × 10^236 | 0.4035 | 11 × 10^9 |
| 0.4007 | 5 × 10^119 | 0.4040 | 75 × 10^7 |
| 0.4008 | 68 × 10^79 | 0.40421 | 29 × 10^7 |
| 0.4009 | 21 × 10^60 | 0.4043 | 21 × 10^7 |
| 0.4010 | 4 × 10^49 | 0.4044 | 14 × 10^7 |
| 0.4015 | 11 × 10^25 | 0.4045 | 10^8 |
| 0.4017 | 12 × 10^21 | 0.4050 | 19 × 10^6 |
| 0.4018 | 36 × 10^19 | 0.4060 | 18 × 10^5 |
| 0.4019 | 17 × 10^18 | 0.4070 | 340000 |
| 0.4020 | 13 × 10^17 | 0.4080 | 102000 |
| 0.4021 | 13 × 10^16 | 0.4090 | 37500 |
| 0.4022 | 17 × 10^15 | 0.4100 | 17200 |
| 0.4023 | 27 × 10^14 | 0.4120 | 5200 |
| 0.4024 | 55 × 10^13 | 0.4150 | 1500 |
| 0.4025 | 129 × 10^12 | 0.4200 | 380 |
| 0.4030 | 47 × 10^10 | 0.4250 | 148 |

## Context and provenance

The starting point is Luke Ivers' [Lean proof of 0.4002](https://github.com/lukeivers/frankl-union-closed-4002-lean4/tree/5a66e6cc573ce790ac6819fd6c2e13584d952714),
which uses the method of Yaoran Yang and Yutong Zhang
[2612.01413v1](https://hexagonmath.org/2612.01413v1).
See [NOTICE](NOTICE) and [LICENSE](LICENSE) for attribution and
the upstream Apache-2.0 terms. The imported version is fixed at
`5a66e6cc573ce790ac6819fd6c2e13584d952714`. The SHA-256 of its
verification receipt is pinned in [verify-upstream.py](verify-upstream.py).

Here 0.4005 is an improvement to the bound in that particular Lean
development. No priority claim is made. Long Mathematics reports stronger
general-family numerical bounds, including
[0.40168055558](https://hexagonmath.org/2612.01607v1) and
[a 0.40177235379 research draft](https://github.com/long-mathematics/frankl-union-closed-sets/tree/main/research/frequency/resampling/mixture/anchor).
Shao and Zhou report a [0.4042005820 bound](https://github.com/Puniru01/frankl-4042/tree/89ce975f63f5c2d6680535bca9ca1281b4c7088a),
and a later Long Mathematics draft reports
[0.40420516155](https://github.com/long-mathematics/frankl-union-closed-sets/tree/c5f8c76dec11af78152b6fde354de157aa490a17/research/frequency/core-margin).
These are reported general-family bounds. This package does not check
their proofs or use their source code. Our finite-size comparisons use
the checked value 0.4005 as their starting point.

## What changes

The development follows Ivers' analytic reduction. For independent input
rows X and Y, record their union G and a random word of labels. Resample
a second pair from the conditional law given this record. Each of the
four unions between the pairs is denoted Uᵢⱼ. For a rule constructed from
coordinate forecasts, the sum of local excesses is bounded above by

    ∑ H(Uᵢⱼ) + 3H(G) − 7H(X).

A certificate makes each excess nonnegative at omission probability
at least 5995/10000, with strict positivity at coordinates of positive
conditional entropy. On a union-closed family with inclusion-monotone
weights, all five output entropies are at most H(X). This is enough for
the strict 801/2000 frequency result.

[prepare.py](prepare.py) and [refine.py](refine.py) copy the required
upstream library into a build directory and apply the local changes.
They never edit the checkout. The upstream challenge and solution files
are excluded.

1. Rename version-specific Lean lemmas and make a few proof terms explicit.
   Use `decide +kernel` for a slow rational smoke-test calculation. Its
   statement stays fixed.
2. Strengthen the small-entropy proof to omission probability at least
   5994/10000. The development name `yang_zhang_lemma4_4003` and some
   generated comments reflect an earlier trial. The accepted cutoff in
   the main reduction is 5995/10000.
3. Keep all 659 grid intervals, 1,266 record forecasts, cell assignments,
   packed pair witnesses and interval enclosures. Move the last internal
   entropy boundary from 0.555 to 0.557. Refit the three dual columns at
   each node and the scalar and vector prices of 327 records over bands
   1, 10, 11 and 12. The exact differences are in
   [certificate-4005.json](certificate-4005.json). The upstream verification
   predicates in `YZCertCheck.lean` remain byte-identical. To reduce
   peak memory on the 16 GiB test machine, [split-pairs.py](split-pairs.py)
   moves the first 45 complete rows of each of the three largest pair
   proofs into separate Lean modules. All computations and row bounds
   remain unchanged.
4. Reuse only the coordinate estimates of `YangZhangReduction.lean` for
   the new growth bound. At this point neither closure nor monotonicity
   of the input weights has entered. Apply the mask cost arguments below.

### Growth and deletion

For a distinguished row M containing all rows, mark non-M inputs as live.
Write a = Pr(X ≠ M). Every output touching M is M. Gibbs' inequality with
unnormalized weight 1 for M and 1/|A| for every other possible output
gives a cost of log 2 plus log |A| times an upper bound on the probability
of a live output. This is [MaskCost.lean](MaskCost.lean).

The independent first union G has live probability at most a². Let K, K'
count the live arms in the first and resampled pairs. The four cross-unions
contain at most KK' live outputs. Pointwise 2KK' ≤ K²+(K')². Both pairs
have the same marginal law of two independent inputs. Consequently
E(K²) = E((K')²) = 2a+2a². This argument in
[TightPost.lean](TightPost.lean) improves the coefficient from 4a+3a² in
[MaskPost.lean](MaskPost.lean) to 2a+5a² in

    7 H(X) ≤ 7 log 2 + (2a+5a²) log |A|.

Here A need only contain all pair unions of live input rows.
Apply this estimate to N independent uniform rows of B collectively
replaced by M with probability 1−a. Use a fresh flag to distinguish M.
The code for live pair unions has size at most |A|^N. Divide by aN and
let N grow to remove the log 2 cost. This is implemented by the
amplification lemmas in [../bridge](../bridge) and their specialization
in [prepare-tight.py](prepare-tight.py).

The two [structural modules](../../structure) insert ∅, identify repeated
columns and, under the failure of 1/2, delete the top row and the largest
row missing each column. The remaining b = m−d−1 rows satisfy b ≥ d > 0
and each degree is at most (b−d)/2. Put s = 1−2(801/2000) = 199/1000.
Applying growth when d > sb, and using the sign of the left hand side
otherwise, gives

    5(d−sb) log m ≤ 7(b+d)(log m−log b).

Bounding the logarithmic loss yields the asymptotic coefficient and
the explicit decimal thresholds above. All logarithms are natural.
The independent bridge directory also retains weaker conditional estimates.

### Saving at one point and dilution

Let d bound every uniform frequency in the family with the empty set
adjoined. Let f be the largest actual frequency and let c = 0.4005. We
already know f > c. Draw a uniform row with probability a = c/f and use
the empty row otherwise. Call this law P. All marginals are at most c,
and a point of maximum frequency has omission probability q = 1−c under
P. This use of dilution is related to the family step in the Long
Mathematics draft cited above.

At the chosen point write K for the number of misses in the first pair
and K′ for the resampled pair. They have the same marginal law. The
expected number of misses in the four cross-unions is E[KK′], bounded
above by E[K²] = 2q+2q². The independent union misses with probability
q². Give each output row weight t if the chosen point is present and
weight 1 otherwise. The total weight is at most m(1+d(t−1)) when t ≥ 1,
and Gibbs' inequality bounds its entropy by

    log m + log(1+d(t−1)) − Pr(point present) log t.

Use t = 8/5 for cross-unions and t = 8/3 for the independent union.
Take the log tangents at 5/4 and 5/3 respectively. The resulting saving in
the combined output bound is at least 2.438547 − 4.92d. The posterior
certificate still gives the lower bound 7H(P) for this weighted sum.
Neither step requires P to be monotone.

Consequently 7 times the following exact entropy loss must pay for
that saving.

    log m − H(P) = (a−a/m) log a + (1−a+a/m) log(a + m(1−a)).

[PointLoss.lean](PointLoss.lean) proves that the loss increases with m and
decreases with a by the tangent inequality for the logarithm. For m ≤ M,
we can therefore use M and c/d. The arithmetic test takes a log tangent
at 1 for the first term and at a chosen power of two for the second term.
If its resulting upper bound multiplied by seven is strictly smaller
than the saving, the supposed maximum d is impossible. This gives the
finite-size conclusions above. The argument does not give a fixed
improvement to the general threshold as M tends to infinity.

### Two points

Assume d < 1/2. The family missing the most frequent point i contains
strictly more than half the rows, hence at least two rows. It is closed
under union. Choose a point j of frequency above c in this subfamily.
Let p be the probability that j is present after dilution.

The uniform probability of j is at most d + p − c, because dilution
multiplies both frequencies by the same a ≤ 1. The probability of j
and not i is at least (1−d)c. Thus multiplying the two individual tilt
weights, their uniform expectation is bounded above by

    1 + (2d+p−c)(t−1) + (d+p−c−(1−d)c)(t−1)².

Apply the Gibbs argument with the same two choices of t and with the
log tangents at the squares of the earlier points. The gain contributed
by a point of diluted frequency p is

    (6p−2p²) log(8/5) + 3(2p−p²) log(8/3).

On [0,c], concavity bounds the gain below by 7.150058 p. A decrease
in p saves even more in the normalization cost via the preceding upper
bound. [TwoArithmetic.lean](TwoArithmetic.lean) checks the resulting
uniform lower bound on the saving, **5.807694 − 12.1642008 d**. The same
exact entropy loss and logarithm estimates give the two-point table.

### A single test on the output distribution

The clipping proof combines the four cross-unions with weight 1/7 each
and the independent union with weight 3/7. Write Q for this law. The same
posterior moment calculation used for one point works at every point at
once. Write g(p) = (12p−5p²)/7. [Output.lean](Output.lean) proves

    Q(i present) ≥ g(P(i present)),
    H(P) + E_Q log b ≤ log ∑ b

for every positive comparison weight b on the family. The second line
comes from Gibbs' inequality and the certified posterior estimate. Here
P is any input distribution with all its marginal probabilities at most c.

Write U for uniform. For every test w between zero and one, perturb U by
using the density 1 + 0.22(E_U w − w). [Perturb.lean](Perturb.lean)
bounds the entropy loss by 0.22²/4 and the change in the probability of
any event from below by −0.22/4. Suppose every uniform marginal is at most
d ≤ 0.41. A point of uniform frequency above c exists by the general
result. Its perturbed frequency is above 0.3455. If all perturbed marginals
were at most c, the one-point saving from this point would exceed seven
times the allowed entropy loss. [PerturbWinner.lean](PerturbWinner.lean)
therefore gives some point with perturbed frequency above c, for every w.

Now use the diluted probability law P described above and a parameter
t > 1. Define the bounded test

    w(x) = min(1, m Q(x) log(t)/(t−1)).

The difference log(t)Q(x) − (t−1)w(x)/m is always nonnegative. Denote
its sum over rows by H. This is bounded by log m − H(P) using the
comparison with b = t on the rows where the difference is positive and
b = 1 elsewhere, followed by log(1+x) ≤ x. See [Clipping.lean](Clipping.lean).

Choose a point with perturbed frequency above c and let f be its uniform
frequency. For the event E that this point is present, the perturbation
gives E_U[w 1_E] ≤ f E_U w + (f−c)/0.22. Summing the nonnegative
difference over E and bounding this by H gives

    log(t) g(af) ≤ H + (t−1) [ f E_U w + (f−c)/0.22 ].

Use c−af ≤ d−f, g(c)−g(af) ≤ 2(c−af) and log(t) ≤ t−1. Since
(t−1)E_U w = log(t)−H, this implies the key bound in
[ClipFinite.lean](ClipFinite.lean).

    log(t) (g(c)−d) − (t−1)(d−c)/0.22 ≤ (1−d)(log m − H(P)).

Replace the deficit on the right with the same upper estimate as in the
one-point proof. The numerical table uses choices t = 2^j. For the
general correction in [ClipRate.lean](ClipRate.lean), it suffices to use
t = √(log m) and the simpler deficit bound (1−a) log m.

### Fractional deletion

The preceding test can be applied a second time. For w between zero and
one write u = E_U w. Suppose u ≤ b ≤ c. Instead of reducing the density by
a fixed small amount, remove a fraction w(x) on each row and renormalize.
The resulting law R has density (1−w)/(1−u) relative to uniform. Its
entropy loss is at most u/(1−u). A point of uniform frequency f has
frequency at least (f−u)/(1−u) under R.

Assume all R frequencies are at most c. A version of the first clipping
estimate with lower input frequency p₀ = (c−b)/(1−b) then implies

    log(r) (g(p₀)−d) − (r−1)(d−c)/0.22 ≤ (1−d)b/(1−b).

Indeed, p₀ minus the actual frequency at any point is at most 2(d−f).
The earlier argument therefore works with a slope bound 4 in place of
2, which is still smaller than 1/0.22. Whenever the displayed inequality
fails for some r > 1, [Balance.lean](Balance.lean) gives a point with
frequency above c under R.

Return to the output Q from the original dilution. For the clipped test
with parameter t, u ≤ log(t)/(t−1). Choose b at least this large. At the
point supplied by the fractional deletion argument, now

    E_U[w 1_E] ≤ f − c + cu.

If 2 log(t) ≤ t−1 then the same comparison as before gives

    log(t) (g(c)−c) − (t−1)(d−c) ≤ (1−c)(log m − H(P)).

[DeleteTests.lean](DeleteTests.lean) checks the two requirements
simultaneously for r = 3 or 4 and t a product of powers of 2, 3 and 5.
The log bounds use the checked Mathlib inequalities on these three primes.
This argument still has a finite range for every fixed d above 0.4005.

### Maximum entropy and the margin for an extra empty-row weight

Assume all uniform frequencies are at most d ≥ c, where c = 0.4005.
Among probability laws on the family with all frequencies at most c,
let P maximize entropy. The empty row makes the constraints feasible.
Write D(S) = log m − H(S) for the deficit of a law S. The uniform law
violates a constraint by the strict general theorem, so D(P) > 0.
Comparison with the diluted uniform law gives D(P) ≤ loss(m,c/d), where
loss is the exact expression from the one-point argument.

If a law T has higher entropy than P, it must have some marginal above c
at a point whose P marginal is exactly c. Otherwise a small mixture of
P and T remains feasible and has higher entropy. This argument only uses
finitely many constraints after restriction to the support. See
[Maximum.lean](Maximum.lean).

Use the average posterior output Q corresponding to P. Its entropy is at
least H(P) by the Gibbs inequality, including for a law with zero entries.
This follows in [Hellinger.lean](Hellinger.lean) by first adding a small
positive constant to all entries of the output test. That module also
derives equality with the uniform law when the entropy is log m.
[Reflection.lean](Reflection.lean) and [OptimalBound.lean](OptimalBound.lean)
give a direct application of this estimate to a law with density
1 + E_U w − w under the uniform law U.

For sharper bounds use w = min(1, a m Q) with a = log(t)/(t−1) ≤ A ≤ 0.3585,
write u = E_U w ≤ a, and use the law R with density (1−w)/(1−u).
Two pointwise estimates are

    3(x−1)² ≤ 2(x+2)(x log x − x + 1),
    (min(1, ax) − a)² ≤ K(a)(x log x − x + 1),   K(a) = 2a(1+2a)/3.

[RationalLoss.lean](RationalLoss.lean) proves the first by differentiating
log x − (x−1)(5x+1)/(2x(x+2)). The derivative (x−1)³/(x²(x+2)²)
changes sign at 1. The zero endpoint follows directly. For the second
estimate, split according to whether ax exceeds 1. The variance of
w is at most E_U[(w−a)²], and the entropy deficit of R is at most the
variance of its density. Hence [Contraction.lean](Contraction.lean) gives

    (1−u)² D(R) ≤ K(a) D(Q) ≤ K(A) D(P).

Choose L ≥ log m and σ ≥ 0 with K(A) < (1−A)²(1−σL). Then
H(R) > (1+σD(P)) H(P). Give one extra weight σD(P) to the empty row
and normalize by 1+σD(P). By concavity this law still has entropy
above H(P). Therefore [ActiveMargin.lean](ActiveMargin.lean) gives an
event E of the form “a given point is present” with

    P(E) = c,     R(E) > (1+σD(P)) c.

The output has Q(E) ≥ g(c). Meanwhile the inequality on R gives

    E_U[w 1_E] ≤ d−c + cu − (1−A)cσ D(P).

The excess comparison from clipping above gives a bound by D(P) on the
spill log(t)−(t−1)u. Combining the event and spill inequalities yields

    log(t)(g(c)−c) − (t−1)(d−c) ≤ (1−c−b) D(P),
    b = (t−1)(1−A)cσ.

When b ≤ 1−c, substitute loss(M,c/d) on the right for m ≤ M.
[MarginBound.lean](MarginBound.lean) gives this criterion and
[MarginTests.lean](MarginTests.lean) reduces its checks to rational
arithmetic for the numerical tables.

For the explicit correction set L = log m ≥ 100, r = (1−c)/c,
X = rL + 2 log(2L), t = 1+X, A = log(2L)/X, σ = r/(X(1−A)).
Then 1+X ≤ 2L and 7A < 1. The cost condition holds since

    (1−A)²(1−σL) = A(1−A) > K(A).

Here b = 1−c, canceling the entire unknown deficit. The inequality
log(1+X) > X log(L)/(rL) follows from log(1+X) ≥ log L + 0.36,
log L ≤ 0.47 √L and log(2L) ≤ 0.54 √L. This proves the claimed
rate in [MarginRate.lean](MarginRate.lean).

## Reproduction

Use a clean Linux directory, Git, Bash, GNU coreutils and Python 3.12.
Run the following from the directory containing this README.

```sh
bash replay.sh --arithmetic-only
```

This fetches the exact upstream revision if it is absent, checks all
required source digests, generates the adapted sources, and recomputes
the integer tests for 70,626 packed pairs and 76,044 corners using only
the Python standard library. For offline use, place the pinned checkout
in `upstream/` first. The arithmetic check takes no logarithm enclosures
on authority for the Lean proof. It is a separate diagnostic of the
integers. Lean checks the enclosures and the analytic statements.

For the formal replay, the tested environment is
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. Use a prepared checkout at
that revision, or prepare one as follows with elan on PATH. The Mathlib
cache needs several gigabytes.

```sh
git clone https://github.com/terramind-org/frontier.git /path/to/frontier
git -C /path/to/frontier checkout --detach d804db3611549231fc27028f56ed708970a92204
export FRONTIER_LEAN=/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
bash replay.sh
```

Set `FRONTIER_LEAN` to an absolute path. Use `bash replay.sh --frequency-only`
for the general numerical bounds without the growth or density corollaries.
The full replay compiles one module at a time and can take tens of minutes.
Generated artifacts go in `adapted/`, `build/` and `logs/`. The script
requires each Lean module to compile successfully. The first invocation
uses two Lean workers and a memory limit of 8500 MB. On a Lean
`memory_exception` it retries once with one worker and 9800 MB, preserving
the first log next to the final one. The source is unchanged. [audit.py](audit.py)
checks the output of `#print axioms` for the main theorems. The allowed
list is `propext`, `Classical.choice`, `Quot.sound`. The older Lean version
issues linter warnings in some imported files. No external verifier run
for the upstream release is reported as validation of this adaptation.

### Optional numerical discovery

The checked files do not depend on SciPy. To rerun the search after
fetching the upstream inputs, use Python 3.12.14, NumPy 2.3.5 and
SciPy 1.17.0, the versions used here.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 search.py
sha256sum certificate-4005.json candidate.json
```

The search maximizes the lowest corner residual by linear programming
with nonnegative multipliers, bounding the second multiplier by 5/2.
Each packed pair witness gives a budget on the average of two scalar
prices plus the dot product of their vectors. For a fixed collection of
vectors this again gives linear inequalities. A bounded linearization
suggests new vectors, and the program recomputes the dot products and
resolves the LP before accepting a step. Rounding uses the original
scale 10^16. No floating-point claim is used as a Lean premise. This
search reproduced the checked witness byte for byte in the tested
environment with SHA-256
`4f07044444b958c36b0c897a896ca28d33c2d421a179a425a38cdeda18cfadc4`.
Floating-point optimizers on other machines may select different points.
Replay always uses the fixed certificate.

The separate program `python3 margin-numbers.py` uses only the standard
library to rediscover the approximate finite-size parameters. Its output
lists d, the powers i, j, h in t = 2^i 3^j 5^h, t, the exponents k and n
for the two log tangents, and integers B and p giving M = B × 10^p.
The Lean tables use fixed integers and check all rational inequalities
directly, independently of this floating-point search.

### Optional upgrade from a local v2, v3, v4 or v5 build

After a complete successful replay, run the following from a **fresh**
v6 `entropy/port` directory in the same Lean environment.

```sh
bash upgrade-v2.sh /path/to/earlier-build/entropy/port
```

This compares the reused Lean sources byte for byte and copies the prior
build and logs. Starting from v2, the script first checks the modules
affected by the change to `PointPost.lean` and the seven new two-point
modules from v3. From v2 or v3, it checks the nine new clipping modules.
From v2 through v4 it checks the six new deletion modules. From any
earlier version supported here it checks the twelve new modules on entropy
optimization, contraction, active constraints, numerical bounds and rate. It uses a symbolic link to the earlier pinned upstream checkout.
For a fully independent replay use the normal reproduction procedure.
