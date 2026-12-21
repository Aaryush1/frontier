# Bounding family size by the maximal incidence columns

Let F be a nonempty family of m distinct finite sets, closed under union.
The incidence column of a point consists of the rows containing it. Count
each distinct nonempty column that is maximal by inclusion once, and let
r denote the resulting number. Write φ = (1+√5)/2 and D = r+1.

[FranklKernel.lean](FranklKernel.lean) proves that if no point occurs
in more than half of F, then

```text
log₂ m ≤ D + ((1−φ/2) D + (1+√D)/2) r.
```

The coefficient of r² is 1−φ/2 ≈ 0.190983. The earlier
`FranklDimension` bound was log₂ m ≤ r². For example, at r = 100
the new upper bound is less than 2,583, compared with 10,000.

The main theorems in namespace `FranklKernel` are as follows.

* `maximal_bound` proves the displayed inequality, expressed using
  natural logarithms.
* `maximal_half` gives the rational one-half conclusion of the
  [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean)
  whenever the family exceeds that bound. A witness can be chosen
  among the maximal columns.
* `trace_bound` gives a more precise inequality for any dominating
  collection J of r points. This means every active column is contained
  in one of the columns of J. If k distinct traces X ∩ J occur, then
  the last factor r in the displayed bound can be replaced by log₂ k.
* `law_exists` is a general lemma about reproducing kernels on finite
  probability spaces, independent of union closure.

The unrestricted conjecture remains open in this work.

## Proof

All logarithms in the proof below are natural. Group rows by their
trace s = X ∩ J. Let n(s) be the size of the corresponding fiber,
p(s) = n(s)/m and H = −E log p(s). Let s,t be independent samples
from p and let u = s ∪ t. Write M = log m and L = log k, so H ≤ L
and E log n(s) = M−H.

### A kernel preserving the feature means

Take W to be the real linear span of the constant one and the
r indicator functions of the points in J. Its dimension is at most D.
Choose positive scales d(s) so that, for every s,

```text
d(s)² = min { sum_t p(t)d(t)f(t)²  |  f ∈ W, f(s) = 1 }.
```

On the logarithms of the scales the map given by the right side,
followed by half the logarithm, is a contraction with constant 1/2
in the maximum norm. The minima exist by compactness of bounded
sublevel sets. Banach's theorem supplies the scales.

For each s divide its minimizing function by d(s), obtaining a unit
vector a(s) under the inner product with weights p(t)d(t). By varying
the minimizer along functions vanishing at s one obtains

```text
⟨a(s),g⟩ = d(s)g(s)   for all g ∈ W.
```

Thus K(s,t) = d(t)a(s)(t) is the inner product of a(s) and a(t).
It is symmetric, K ≤ 1 and K(s,s) = 1. It reproduces the functions
of W in the form

```text
sum_t p(t)K(s,t)g(t) = d(s)g(s).
```

By symmetry the operator g ↦ sum_t p(t) g(t) a(t) is the identity
on W. Expanding in a basis and taking the trace gives
E[1/d(s)] = dim W ≤ D. Put δ = E d(s). Then

```text
1/D ≤ δ = E K(s,t),       E K(s,t)² ≤ δ.
```

The last inequality follows by averaging
2K(s,t)² ≤ d(s)d(t)(a(s)(t)² + a(t)(s)²) and using the unit norms.

### Reweighting the projection estimate

For each fixed s the weights

```text
q_s(t) = p(t)(1−K(s,t)) + d(s) [s=t]
```

are nonnegative and preserve the means of all functions in W. They
therefore sum to one and still give each point of J frequency at most
one half. Delete from rows of fiber s all points that occur in any row
of fiber t. Domination implies that every point is deleted with
probability at most one half under q_s. Write c(s,t) for the logarithm
of the number of distinct projected rows. By the weighted projection
bound from `FranklDimension`, log n(s) ≤ 2 sum_t q_s(t)c(s,t).

The diagonal term vanishes since c(s,s) = 0. Also the union of a row
of each fiber recovers both projections, so c(s,t)+c(t,s) ≤ log n(u).
Averaging and using symmetry gives

```text
M − H ≤ E [(1−K(s,t)) log n(u)].
```

### Bounded cost and entropy

Set B(u) = −log max(p(u),1/k). Then 0 ≤ B(u) ≤ L and
log n(u) ≤ M−B(u). The total of the output weights max(p(u),1/k)
over all traces is at most two. The independent-union inequality
from `FranklSeven.priced_trace` gives E B(u) ≥ (φ/2)H − log 2.

For any x, any 0 ≤ z ≤ L and a = √D we have

```text
4a xz ≤ 2a Lx + L a² x² + L.
```

Apply this to x = K(s,t) and z = B(u) and average. Using both moment
bounds yields E[K(s,t)B(u)] ≤ δ(1+√D)L/2. Combining gives

```text
M−H ≤ (1−δ)M − (φ/2)H + log 2 + δ(1+√D)L/2.
```

Now use H ≤ L and 1/δ ≤ D. Finally k ≤ 2^r, and choosing one point
per maximal active column yields a dominating J.

## Replay

Use Linux, Bash, Python 3, elan and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
The accompanying sources are located automatically if they are in
this directory or adjacent directories named `dimension` and `seven`
(with optional prefix `release-`). Otherwise set `FRANKL_DIMENSION`
to the directory containing FranklDimension.lean and `FRANKL_SEVEN`
to the directory containing PriceEntropy.lean and FranklSeven.lean.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
sha256sum -c SHA256SUMS
bash replay.sh
```

The replay checks the companion source digests, rebuilds all four
modules in a fresh temporary directory, treats warnings as errors,
and audits all printed axiom reports against `propext`,
`Classical.choice` and `Quot.sound`. The archived Lean log can also
be audited separately by running `python3 audit.py`.
This is a local proof of a partial result. There is no Frontier verdict
on the unrestricted conjecture here.

The proof was written by OpenAI GPT-6 with Lean, Mathlib, Formal
Conjectures, Bash and Python. The normalization is an application
of the idea of ℓ¹ Lewis weights, including the contraction method
of Michael B. Cohen and Richard Peng, *ℓₚ Row Sampling by Lewis
Weights* (2015). The projection and entropy arguments use Shearer's
inequality and the independent-union entropy method of Gilmer,
Sawin, Chase and Lovett, Boppana and others, as explained in the
companion modules. No priority claim is intended.
