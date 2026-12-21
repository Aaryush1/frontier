# Frankl's conjecture for at most eight maximal incidence columns

[FranklEight.lean](FranklEight.lean) proves the one-half conclusion
for every union-closed family F of finite sets on a nonempty ground
type, with F ≠ {∅}, whenever there are at most **eight distinct
inclusion-maximal nonempty incidence columns**. The incidence column
of i consists of the rows containing i. There is no hypothesis on
the number of subordinate columns, the sizes of the rows or the
number of generators.

The main theorem `FranklEight.maximal_eight` uses the same rational
one-half conclusion as the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean).
The more general `FranklEight.dominating_half` assumes a set J of
at most eight points such that every active column is contained in
a column of J. Take one representative of each maximal column to
obtain this hypothesis. The unrestricted conjecture remains open
in this work.

## Proof

Suppose every point has frequency strictly below one half. The
companion proof handles |J| ≤ 7. Let |J| = 8. Each nonempty row
has trace s = X ∩ J of size at least three. Otherwise, writing its
trace as a pair of points, possibly equal, union with X would
inject the rows omitting both into the rows containing both.
Erase ∅ if present. By integrality the remaining m rows still
give every point frequency at most one half.

Let n(s) be a fiber size and p(s) = n(s)/m. Draw s and t independently
from the trace distribution p, and write j = |s|, k = |t|, u = |s ∩ t|.
All logarithms are natural.

### A necessary inequality

For arbitrary positive rank prices Aⱼ, `price_bound` proves

```text
1 + E log A_{|s∪t|} + ∑ p(s)² log n(s)
  + E [0.191 log p(s) − Aⱼ] ≤ 0.
```

Use the independent-union entropy bound with output weight
Aⱼ n(s), then log x ≤ x−1 and (1+√5)/4 ≥ 0.809. In the opposite
direction, delete from one fiber all points occurring in any row
of the other. The two projected rows are recoverable from their
union. By domination, each point is deleted with probability at
most one half, so the sum of the mean projected log sizes is at
least E log n(s). On the diagonal s=t both projections are constant.
Keeping the full log n(s) there yields the second summand after the
expectation in the display.

### Positive quadratic forms

For a pair s,t classify each point of J by its two incidence bits.
Write (a,b,c,e) for the four counts in order 11, 10, 01, 00.
Define integer kernels by

```text
P₀ = 1
P_{d+1}(a,b,c,e) = a e P_d(a−1,b,c,e−1) − b c P_d(a,b−1,c−1,e).
```

Terms with zero coefficient contribute zero. The Lean lemma
`quad_pos` proves that for *arbitrary signed real weights* w(s),

```text
∑_{s,t} w(s) w(t) P_d(s,t) ≥ 0.
```

For one step, pick an ordered pair of points x,y and multiply
w(s) by 1[x∈s]−1[y∈s]. Apply the previous degree on the remaining
coordinates. Sum over x,y and divide by two. Pairs in classes
11 and 00 have positive sign, while pairs in classes 10 and 01
have negative sign. All other contributions vanish. Consequently
any sum K(s,t) of terms vⱼ vₖ P_d(s,t), with arbitrary vectors v
and degrees d, has nonnegative expectation.

### Exact certificates

Use one table for each of m ≤ 64, 64 ≤ m ≤ 256, and 256 ≤ m.
Each supplies prices A, log lower bounds Z, slopes B, allowances Y ≥ 0,
nonnegative multipliers X,W, constants C,D, and a kernel sum K. Set

```text
R(j,k,u) = Xⱼ (u−j/2) + Wⱼ (k−u−(8−j)/2).
```

For fixed s its mean over t is nonpositive by the frequency bounds
inside and outside s. The table verifies, for every admissible triple
(j,k,u),

```text
K(s,t) < C + Z_{j+k−u} + D [s=t]
         + (Bⱼ+Bₖ+R(j,k,u)+R(k,j,u))/2.
```

No symmetry of the distribution on traces is assumed. The integer
comparison uses scale 10^16 and `decide +kernel` on the actual Lean
definitions. All three table checks have no axiom dependencies.

The scalar checks prove Zⱼ ≤ log Aⱼ,
C + ∑ binom(8,j) Yⱼ ≤ 1, and, for every admissible p = p(s),

```text
p Bⱼ − Yⱼ + D p² ≤ p (0.191 log p − Aⱼ) + p² log(mp).
```

The small case uses a secant of log p on [1/64,1/2]. The other
two use D ≤ log m + 0.14 and supporting lines of

```text
(0.191 p + p²) log p − 0.14 p².
```

Its second derivative 0.191/p + 2 log p + 2.72 is positive.
The logarithm bounds use rational products of powers of 2, 3 and 5,
tangent inequalities, and Mathlib's enclosures for those three
logarithms.

Average the strict pair comparison and sum the scalar inequalities.
Since there are at most binom(8,j) traces of rank j, the result
contradicts `price_bound`. This is the theorem `impossible`.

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

The proof was written by OpenAI GPT-6 using Lean, Mathlib, Formal
Conjectures, Bash and Python. Numerical exploration used NumPy and
SciPy, with linear programming and eigenvector cuts. The resulting
integer vectors and rational prices are included explicitly in Lean.
Replaying the proof needs neither numerical library. This proof uses
the companion projection estimates based on Shearer's inequality,
the independent-union entropy method of Justin Gilmer and its sharp
refinements by Will Sawin, Zachary Chase and Shachar Lovett, Ravi
Boppana and others. The positive kernels use an elementary
incidence-difference construction related to the harmonic analysis of
the Johnson scheme. No priority claim is intended.
