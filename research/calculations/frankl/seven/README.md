# Frankl's conjecture for at most seven maximal incidence columns

For a union-closed family F of finite sets with F ≠ {∅} on a nonempty
ground type, **some point occurs in at least half of F whenever the
number of distinct maximal nonempty incidence columns is at most
seven**. An incidence column consists of the rows containing a point.
Maximality is by inclusion among all these columns. The total number
of columns, including distinct subordinate ones, is unrestricted.

[FranklSeven.lean](FranklSeven.lean) proves this result as
`FranklSeven.maximal_seven`, with the same rational one-half
conclusion as the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean).
More generally, `FranklSeven.dominating_half` applies if a set J of
at most seven points dominates F, meaning that each nonempty column is
contained in the column of some point in J. Taking one representative
of each maximal column gives such a J. This leaves the unrestricted
Frankl conjecture unresolved.

## Proof

Suppose for a contradiction that all points occur in strictly fewer
than half the rows. Every nonempty row X has a trace s = X ∩ J of size
at least three. Indeed, if s consists of i and j, possibly equal,
then every row omitting both points is disjoint from X by domination.
Union with X injects the rows omitting both points into the rows
containing both. Thus the two degrees sum to at least the family size.

Erase the empty row if present. This leaves a nonempty union-closed
family and every point still has frequency at most one half by
integrality. Write m for the new family size, B(s) for the fiber of
rows with trace s, n(s) for its size, and p(s) = n(s)/m. Let s,t be
independent traces sampled according to p and u = s ∪ t. Use natural
logarithms and write

```text
H = −E log p(s),    L = E log n(s) = log m − H,
R = E |s| ≤ 3.5,    P = Pr(|s| = 3).
```

By the half-frequency ceiling and independence, E |u| ≥ 1.5 R. The
two rational tables used in the proof are

| j | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| a(j) | 0.3045 | 1.0412 | 2.271 | 4.9545 | 6.891 |
| q(j) | 0.0215 | 0.003 | 0.00015 | 0.0138 | 0.0268 |

Choose output weights w(s) = a(|s|) n(s). The cross-entropy inequality
`FranklPrice.pricedGrowth` in [PriceEntropy.lean](PriceEntropy.lean)
applies to arbitrary positive weights on the union outputs. Its
proof uses a finite splitting induction and the scalar binary entropy
inequality h(xy) ≥ φ(xh(y) + yh(x))/2, where φ is the golden ratio.
With φ/2 ≥ 0.809 and log z ≤ z − 1, the upper bound becomes

```text
E log w(u) ≤ log(sum_s w(s)) − (φ/2) H
           ≤ L + 0.191 H + E a(|s|) − 1.
```

For the lower bound, let c(s,t) be the logarithm of the number of
distinct projections of rows of B(s) obtained by deleting every point
appearing in any row of B(t). Domination implies each point is
deleted with probability at most one half. The weighted projection
inequality proved in the accompanying `FranklDimension.lean` gives
2 E c(s,t) ≥ L. The union of two rows recovers both projections, so
c(s,t) + c(t,s) ≤ log n(u). Also c(s,s) = 0.

The verified inequality log a(j) ≥ 0.78(j − 3.5) + 0.45 [4 ≤ j ≤ 6]
− 0.8 gives a bonus when s and t are distinct triples. When s = t is
a triple, use log n(s) + 0.45/n(s) ≥ 0.45 to recover the bonus.
The expectation of the diagonal correction is at most 0.45/m.
Using P² ≥ 2 · 0.77 P − 0.77², the resulting bound is

```text
E log w(u) + 0.45/m ≥ L + 0.78(1.5 R − 3.5)
                        + 0.45(2 · 0.77 P − 0.77²) − 0.8.
```

Combine both bounds, using R ≤ 3.5, to obtain

```text
0 ≤ 0.191 H + E d(|s|) + 0.45/m
d(j) = a(j) − 1 − 0.78(1.5j − 3.5) + 0.8 + 0.45 · 0.77²
       − 2 · 0.45 · 0.77 [j = 3] − 0.64(j − 3.5).
```

But `FranklSeven.one_price` gives the following strict inequality for
each observed trace of size j, with p = p(s) ≥ 1/m.

```text
p (−0.191 log p + d(j) + 0.45/m) < 0.191 (q(j) − p).
```

For m ≥ 10, apply d(j) + 0.045 < 0.191 log q(j) and the tangent
bound on log(q(j)/p). For smaller m use d(j) ≤ −0.74 and
0.191 log m + 0.45/m ≤ 0.54. The logarithm estimates use Mathlib's
certified bounds on log 2, log 3 and log 5 and tangent inequalities
at rational arguments. All these estimates are checked in Lean.
Finally, sum over all observed traces. The q weights on all subsets
of a seven-element set of sizes three to seven total just
19681/20000. This makes the right side of the summed inequality
negative, a contradiction.

## Replay

Use Bash, Python 3, elan and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. Set `FRANKL_DIMENSION`
to the accompanying `FranklDimension.lean` if the latter is outside
this directory and the adjacent `dimension` or `release-dimension`
directories. The replay verifies its SHA-256 digest.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
sha256sum -c SHA256SUMS
bash replay.sh
```

The replay builds all three modules from source in a fresh temporary
directory, treats warnings as errors and checks each printed axiom
report against `propext`, `Classical.choice` and `Quot.sound`.
Run `python3 audit.py` to audit just the two archived Lean logs.
This is a local Lean check of a partial result. There is no Frontier
verdict for the unrestricted conjecture here.

The proofs were written by OpenAI GPT-6 with Lean, Mathlib, Formal
Conjectures, Bash and Python. Exploratory optimization using NumPy
and SciPy helped identify constants. The Lean proof needs neither
library. The proof uses the independent-union entropy method of
Justin Gilmer and its sharp refinements by Will Sawin, Zachary Chase
and Shachar Lovett, Ravi Boppana, and others, together with the
projection form of Shearer's inequality. No priority claim is intended.
