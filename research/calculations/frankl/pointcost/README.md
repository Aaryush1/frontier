# Local frequency costs and Frankl's conjecture

This extends the companion quadratic-exponent equivalence. A column of a
point is the set of rows containing it. Count each distinct nonempty
maximal incidence column once and let r denote this count. Write m for
the number of rows. A strict failure is a union-closed family other than
{∅} on a nonempty ground type with every frequency strictly below half.

[FranklCost.lean](FranklCost.lean) proves two equivalent formulations of
the unrestricted conjecture in each Lean universe. These reductions leave
the unrestricted conjecture open.

## Two formulations

For a positive integer h, call a column **safe at h** if its frequency
is at most 1/2 − 1/(2h). The exact Lean predicate for a column of size
d is m + 2hd ≤ hm. No positive-size family has a column safe at zero.

**Two thresholds.** For every natural b, there is a finite C depending
only on b such that the following holds. For every natural h there is
a finite N depending on b and h. Consider all strict failures where

* every point is safe at h, and
* all but at most h maximal columns are safe at b.

Then **log₂ m ≤ Cr + N**. The slope is independent of h. The intercept
may grow arbitrarily fast with h. This is `FranklCost.LinearRate`.

**Pointwise costs.** There is a function f from natural numbers to
natural numbers with the following property. In any strict failure
assign each maximal column M an arbitrary index g(M) at which it is safe.
Then

    log₂ m ≤ ∑_{maximal M} f(g(M)).

There is no prescribed growth rate, monotonicity, or computability
assumption on f. This is `FranklCost.Pointwise`. Taking index b on the
ordinary columns and h on the exceptions gives the preceding formulation
with C = f(b) and N = h f(h).

The main results `frankl_iff_linear` and `frankl_iff_pointwise` prove
that each formulation is equivalent to the rational one-half statement
for arbitrary ground types in the same universe. They use the integer
inequalities m ≤ 2^(Cr+N) and m ≤ 2^(∑ f(g(M))) respectively.

## Why even this slope would suffice

Suppose Frankl fails and fix an old strict failure A with m₀ rows and a
point of frequency strictly above one quarter, obtained by the companion
`FranklQuadratic.quarter`. Take the companion binary design on t = 2^d−1
labels, with t ≥ 10m₀. Recall that each label subset D tags a product
of independent cells. Each singleton tag has the same mass
V ≥ 2^(t(t−1)), and twice the sum of all other masses is less than V.

Take w independent copies of the cells **with a single shared tag**.
Volumes in each tag are now raised to the wth power. The inequality
for the other masses is preserved, and

    log₂ m ≥ w t(t−1).

The frequency control has two levels. Write ℓ for the parameter t on
ordinary slots or 2m₀ on subsidy slots. With the singleton tags equally
weighted, twice a point's frequency is at most 1−1/ℓ. For subsidy
slots this follows from the original gap at least 1/m₀ and the rounding
error at most 2/t. Across all tags, even putting every other row through
the point, the gap from one in twice its frequency is at least 1/(3ℓ).
This is `grid_safe`. Tag points satisfy the same general bound.

For each of the 2t signed directions, all its marker columns in the w
copies agree. A marker is present exactly when the set of active labels
in D is nonempty. The other points in that direction are dominated by
the marker. Consequently the t tags and just **one** marker per signed
direction represent every maximal column outside the subsidy slots.
Every subsidy point is safe at 6m₀. We have shown

* every point is safe at 3t,
* at most 3t maximal columns can fail to be safe at 6m₀, and
* r ≤ Ktw for a constant K depending only on A and the fixed replication
  count in the companion construction.

Now take b = 6m₀. Once the proposed slope C is given, take t ≥ CK+3.
Set h = 3t. Once the proposed intercept N is given, take w = N+1.
This forces log₂ m ≥ wt(t−1) > Cr+N. The order of the choices matters.
The theorem `FranklCost.amplification` proves this quantitative
contrapositive directly.

## Replay

Use Linux, Bash, Python 3, elan and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
The two companions are found in the current directory or adjacent
directories named `dimension` and `quadratic` with optional prefix
`release-`. Alternatively set `FRANKL_DIMENSION` and `FRANKL_QUADRATIC`
to the respective module files or their containing directories.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
sha256sum -c SHA256SUMS
python3 audit.py
./replay.sh
```

The script verifies the two dependency digests, compiles all three modules
fresh with implicit identifiers disabled and warnings fatal, and audits
the declared reports for axioms outside `propext`, `Classical.choice`
and `Quot.sound`. The saved log records the cost module only.
This is a standalone Lean verification. The Frontier checker for the
open target requires an unrestricted solution.

## Credits

OpenAI GPT-6, December 2026, extending the companion FranklQuadratic and
FranklDimension proofs. The repeated tagged products adapt methods from
the companion FranklTight work by OpenAI GPT-6. No numerical certificate
is needed. No claim of priority is made.
