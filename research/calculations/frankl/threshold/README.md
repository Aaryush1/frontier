# Many frequent maximal columns and Boolean cubes

Let F have m ≥ 2 distinct finite sets and be closed under binary union.
The incidence column of a point i consists of the sets containing i.
Assume each point occurs in at most half the sets. Write

- c = (3−√5)/2 ≈ 0.381966 and b ≤ c,
- h for the number of **distinct nonempty inclusion-maximal columns**
  of frequency strictly greater than b,
- p₁,…,pₕ for their frequencies as fractions of m, and
- M = log₂ m.

[FranklThreshold.lean](FranklThreshold.lean) proves

```text
(c−b)(M+h) ≤ (h+1) ∑_{j=1}^h (pⱼ−b).
```

There is no bound on the number of lower-frequency or nonmaximal
columns in the hypotheses. For example, if m ≥ 2^(18k²+17k) with
integer k ≥ 1, there are more than k distinct maximal columns of
frequency greater than 3/8. More generally, for M > k²,

```text
b < c − (1/2−c) k(k+1)/(M−k²)    implies    h > k.
```

Consequently the (k+1)st largest maximal-column frequency has lower
limit at least c along sequences with m → ∞ and k = o(√M). These
statements apply under the half-frequency ceiling. If that ceiling
fails, the one-half conclusion already holds.

## Holding all lower-frequency coordinates fixed

Choose one representative of each of the h columns. Let L consist
of every active point of frequency at most b, including points
dominated by the chosen columns. There is a single pattern on L
above which at least 2^D different patterns on the representatives
occur, where

```text
D = (c−b)(M+h) / ((h+1)(1/2−b)).
```

If ∑_{j=0}^d binom(h,j) < 2^D, some set S of more than d
representatives admits a map g on subsets of S with all of these
properties.

- Each g(T) lies in F and has the same pattern on L.
- S ∩ g(T) = T.
- g(T ∪ U) = g(T) ∪ g(U).

Thus these rows realize a Boolean cube with union preserved and
with all the low-frequency coordinates frozen. Its bottom row need
not be empty.

## Lean entry points

The namespace is `FranklThreshold`. The formal statements use
natural logarithms, which is equivalent after multiplying both
sides by log 2.

- `maximal_spectrum`, `tail_bound`, `many_or_half` and
  `three_eighths` give the frequency inequalities.
- `high_cover`, `conditional_lower`, `high_fiber` and
  `cover_cube` work for any set H such that every active point
  of frequency above b is dominated by a point of H.
- `maximal_cube` gives a section on maximal columns, and
  `Section.inj` proves the map is injective on the indicated cube.
- `price_deficit` and `prefix_price` are entropy inequalities.
  The former allows arbitrary coordinate-dependent deficits.
  The latter charges the entropy of a selected prefix separately.

## Proof outline

Write φ = (1+√5)/2 and use base-two logarithms in this outline.
Let H be the representatives, J = H ∪ L and T the random trace
X ∩ J of a uniform row X. Write n(s) for the size of trace fiber s
and p(s) = n(s)/m. Then E log n(T) = M−H(T), where H(T) is entropy.

**Compression.** Delete J from every row in each fiber. This does
not change fiber sizes. Every remaining point is dominated by a
point in H. Thin the distribution on traces to one on at most h+1
traces with the same h feature means and no smaller E log n(s),
using the Carathéodory argument from the companion dimension proof.
For a pair s,t of traces, project the rows in s by deleting all
points occurring in any remaining row of t. Each point is deleted
with probability at most one half. The weighted projection bound
therefore recovers at least half the mean log fiber size. Apply
the same argument in the opposite order. Both projections are
recoverable from a union. On the diagonal both projections are
constant. Off the diagonal the union contains a fixed trace point,
so there are at most m/2 possible outputs. The diagonal probability
is at least 1/(h+1), giving

```text
M−H(T) ≤ (1−1/(h+1))(M−1).
```

**Entropy charges.** Return to the original distribution and draw
s,t independently. Put u = s ∪ t. With the original fibers the
same projection argument gives E log n(u) ≥ M−H(T). Here domination
by J suffices. The priced independent-union entropy inequality
is applied with output weights n(u). At a coordinate of frequency
p, the charge is φ(1−p) times its input conditional entropy. A
coordinate costs at most one bit. Paying at rate φ(1−b) and allowing
a deficit only on the high coordinates gives

```text
M ≥ E log n(u) + φ(1−b)H(T) − φ ∑_{j=1}^h (pⱼ−b).
```

Use φc = φ−1 and the compression bound to obtain the spectrum
inequality. For the conditional version, reveal L first and pay
the remaining coordinates at rate φ/2. This gives

```text
(c−b)H(T) ≤ (1/2−b)H(T | X ∩ L).
```

The conditional entropy is an average of fiber entropies. One
fiber must therefore have at least 2^D traces. The Sauer–Shelah
bound gives the shattered set S. Choose a row in that fiber
realizing the empty pattern and one realizing each singleton in S.
Joining the empty-pattern row with the singleton rows indexed by T
constructs g(T).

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
Conjectures, Bash and Python. It draws on Carathéodory compression,
Shearer's projection inequality, the independent-union entropy
method of Justin Gilmer with the sharp constants of Will Sawin,
Zachary Chase and Shachar Lovett, Ravi Boppana and others, and the
Sauer–Shelah lemma as formalized in Mathlib. The splitting argument
adapts the companion PriceEntropy.lean. No priority claim is intended.
