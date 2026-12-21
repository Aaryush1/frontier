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

### Stronger bounds for bounded families

[PointFinite.lean](PointFinite.lean) gives a family-size test for any
proposed d ≥ 0.4005. [PointThresholds.lean](PointThresholds.lean) proves
28 instances. Here m again counts the empty set once, and **all** the
quoted lower bounds are strict and concern the original family. For example
`FranklPoint.above_4020` gives more than 40.2% through 33 billion rows.
These are unconditional for families in the specified size range.

| Lower bound | Maximum m | Lower bound | Maximum m |
| ---: | ---: | ---: | ---: |
| 0.4006 | 10^120 | 0.4024 | 58 × 10^7 |
| 0.4007 | 6 × 10^61 | 0.4025 | 27 × 10^7 |
| 0.4008 | 17 × 10^41 | 0.4030 | 14 × 10^6 |
| 0.4009 | 25 × 10^31 | 0.4035 | 21 × 10^5 |
| 0.4010 | 3 × 10^26 | 0.4040 | 52 × 10^4 |
| 0.4015 | 36 × 10^13 | 0.4050 | 72000 |
| 0.4017 | 35 × 10^11 | 0.4060 | 20000 |
| 0.40178 | 8 × 10^11 | 0.4070 | 7900 |
| 0.4018 | 59 × 10^10 | 0.4080 | 3800 |
| 0.4019 | 12 × 10^10 | 0.4090 | 2000 |
| 0.4020 | 33 × 10^9 | 0.4100 | 1300 |
| 0.4021 | 10^10 | 0.4120 | 610 |
| 0.4022 | 35 × 10^8 | 0.4150 | 250 |
| 0.4023 | 13 × 10^8 | 0.4200 | 90 |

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
This package does not check their proofs or use their source code.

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
requires each Lean invocation to exit successfully. [audit.py](audit.py)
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
