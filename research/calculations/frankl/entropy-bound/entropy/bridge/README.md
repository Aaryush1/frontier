# A conditional entropy argument for Frankl's conjecture

These files prove the implications of a masked entropy estimate. The estimate
itself is an explicit hypothesis, `FranklMask.MaskBound c`. This directory
does not prove that hypothesis at the proposed cap of 0.4003. Any separate
certificate must establish the precise hypothesis before these consequences
can be said to hold unconditionally. The unrestricted half-frequency
conjecture remains open here.

The input inequality is motivated by the posterior resampling approach of
Y. Yang and Y. Zhang, and Luke Ivers' [Lean development for
0.4002](https://github.com/lukeivers/frankl-union-closed-4002-lean4).
The structural reduction comes from the separate structure track's
`Base.lean` and `Peeling.lean`. The Lean proofs here are written independently.
No claim of priority is made.

## Growth argument

Suppose all unions of pairs from the nonempty family B are in A, and
every coordinate appears in at most a fraction p of B, with 0 ≤ p ≤ c < 1.
Set a = (1−c)/(1−p). For each natural N draw a uniform tuple of N rows of
B with probability a. With probability 1−a, return a distinguished mask
containing every bit, including a fresh flag absent from all tuples. Every
bit has probability at most 1−a+ap = c. The entropy of this input is at
least a N log |B|. Unions of ordinary tuples belong to an output list of
size at most |A|^N. The mask hypothesis therefore gives

    7 a N log |B| ≤ 7 log 2 + (4a+3a²) N log |A|.

Since this holds for every N and a is positive, it implies

    7 log |B| ≤ (4+3a) log |A|.

The proof works over arbitrary ambient types with decidable equality. Only
the finite support of B is used. The flag distinguishes the mask even when
a full row is present. No independence between arms is assumed for the
four cross terms of the posterior inequality.

## Canonical rows and explicit bounds

Let m count rows after inserting the empty row, d count distinct nonzero
incidence columns, and b = m−1−d. A family failing Frankl's conclusion
can be projected to one representative per column and have its d+1
canonical rows deleted. The remainder has b ≥ d > 0 rows and each
coordinate occurs at most (b−d)/2 times. All its pair unions lie in the
projected family. With s = 1−2c > 0 the growth result gives

    3(d−s b) log m ≤ 7(b+d)(log m − log b).

When the left coefficient is nonpositive the inequality is immediate.
Bounding the log ratio with the hyperbolic sine inequality gives

    6(d−s b) log m ≤ 7(2d + d²/b + 2).

Consequently, if ε > 0 and log m ≥ 35/(6sε), a counterexample must satisfy

    m−1 ≥ ((1+s)/s − ε)d.

At c=4003/10000 the limiting coefficient is 5997/997, and log m ≥ 30/ε
suffices. The exact log comparison in `MaskDecimal.lean` avoids this
asymptotic estimate for concrete ratios. The theorem `half_4003` checks
the pairs in the following table. Assuming the mask bound, any row of the
table whose two conditions are both met implies the full half-frequency
conclusion for that family.

| Lower bound on m | Upper bound on (m−1)/d |
| ---: | ---: |
| 10^6 | 5 |
| 10^8 | 5.25 |
| 10^11 | 5.5 |
| 10^22 | 5.75 |
| 10^49 | 5.9 |
| 10^86 | 5.95 |
| 10^223 | 5.99 |
| 10^370 | 6 |
| 10^554 | 6.005 |

## Reproduction

After the pinned Frontier module `FormalConjectures.Wikipedia.UnionClosed`
has been built, run `./replay.sh`. Set `FRONTIER_LEAN` to the checkout's
`lean` directory and `FRANKL_STRUCTURE` to the directory containing the
structural lemmas if they differ from the defaults. The script places
compiled modules in `build/` and checks the theorem dependencies. The
arithmetic at 0.4002 in `MaskArithmetic`, `MaskCanonical` and `MaskRatios`
is retained separately. The general version in `MaskStrong` uses the same
deletion structures and covers other caps as well.
