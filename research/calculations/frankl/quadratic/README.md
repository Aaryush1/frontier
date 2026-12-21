# Frankl and the quadratic exponent in the number of maximal columns

An incidence column is the set of rows containing a given point. Count each
distinct nonempty column that is maximal by inclusion once, and call the
count r. Write m for the number of rows. A **strict failure** is a
union-closed family other than {∅} on a nonempty ground type with every
point occurring in strictly fewer than half the rows.

[FranklQuadratic.lean](FranklQuadratic.lean) proves the following equivalence
in each fixed Lean universe, over ground types of arbitrary size.

* Frankl's union-closed sets conjecture holds.
* Uniformly over strict failures, **log₂ m = o(r²)** as r tends to infinity.

The formal statement of the second condition uses integers only. For every
natural k there must be a threshold N such that m^k ≤ 2^(r²) for every
strict failure with r ≥ N. The existing companion result
`FranklDimension.maximal_bound` is m ≤ 2^(r²) and applies even when
frequencies of exactly one half are permitted. The equivalence explains
the difficulty of reducing the order of that exponent.

This is a reduction. **Neither the existence nor the impossibility of a
strict failure is asserted.** In particular this is no proof of the
unrestricted conjecture.

## Checked statements

In namespace `FranklQuadratic` the main results are as follows.

* `amplification` starts from failure of the unrestricted conjecture.
  For some fixed positive integer C and arbitrarily large t, it produces
  a strict failure with m ≥ 2^(t(t−1)) and r ≤ Ct.
* `quadratic_failures` obtains one positive integer k such that for
  arbitrarily large r there are strict failures with m^k > 2^(r²).
* `frankl_iff_subquadratic` proves the equivalence. The proposition
  `Frankl` uses the rational half-frequency conclusion in
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean).
* `Scheme.result` verifies the construction for any matching and submatrix
  meeting the hypotheses. `binaryDesign` and `Regular.down` supply them.

## Construction

**Starting point.** Suppose there is a strict failure A. Choose a point x
of positive frequency p. If p ≤ 1/4, square the family and append a marker
for the occurrence of x in either copy. Its frequency 2p−p² is below
one half and at least 7p/4. All old frequencies are unchanged. Iterating gives
a strict failure with 1/4 < p < 1/2. This is the elementary lemma
`quarter`. Write a and b for the numbers of rows omitting and containing
x respectively. Put m₀ = a+b, so 0 < b < a. Choose a fixed integer L with
64(b/a)^L ≤ 1.

**Binary design.** Let J be the t = 2^d−1 nonzero d-bit vectors,
choosing d large enough that t ≥ 10m₀. Use J both for labels and directions.
The set R(i) contains the directions v with binary scalar product i·v = 1.
Every row and column has (t+1)/2 ones. Two different rows disagree in
(t+1)/2 directions and overlap in (t+1)/4. Hall's theorem gives a
matching f(i) ∈ R(i). Repeatedly removing a matching gives a regular
submatrix S of R with row and column sum s = floor(bt/m₀).

**Tags.** Take one Cartesian product for each nonempty subset D of J.
On a separate copy of J each row records D itself. This makes products
disjoint, and union joins their tags. There are two kinds of slots in
each product. A slot has its own disjoint ground set.

**High multiplicities.** The first 2t slots are the two signs of each
direction v. Each label i activates the sign of i·v except that its
matching incidence (f(i),true) is deleted. A label activates t−1 slots.
Each slot is activated by exactly (t−1)/2 labels. The local choices
depend on the set of active labels in D.

* No active label gives the empty row alone.
* A single active label i gives the full private set, including a marker,
  or that set with one of 2^t−1 points private to i deleted. There are
  2^t choices in total.
* Two or more active labels force the full private set. Two rows missing
  points private to different labels always have full union.

Thus every point in a slot is dominated by its marker. A singleton tag
has 2^(t(t−1)) choices from these slots. A mixed tag has at most
2^(t(t+3)). For two labels, each differing direction gives two singly
activated slots before deletions, and deleting two incidences adds at
most two. For three or more labels, a direction can contribute two only
when there are three labels and one of their incidences is deleted.
There are at most three such directions.

**Subsidy slots.** Use 8m₀L copies of all t directions. A slot at v
uses the b rows containing x when v belongs to S(i) for any i in D.
Otherwise it uses the a rows omitting x. These slices are stable under
union because the choice of slice combines by Boolean OR. For singleton
tags the fraction of labels using the smaller slice is s/t. Rounding
from b/m₀ changes the average frequency of any old point by at most 1/t.
The original gap was at least 1/(2m₀). Consequently twice the sum of
these singleton frequencies is at most t−1. The same bound holds in
the high slots by the number of labels that can activate a slot.

Let n count the directions selected by a mixed tag. Two distinct
submatrix rows overlap in at most (t+1)/4, so n ≥ 2s−(t+1)/4. The
strict inequality 4b > m₀ and the size condition on t imply
8m₀(n−s) ≥ t. In the subsidy slots the ratio of mixed to singleton
volume is therefore at most (b/a)^(Lt) ≤ 64^(−t).

**Combination.** Each singleton tag has the same volume V, at least
2^(t(t−1)). Each mixed tag has volume at most 2^(4t)·64^(−t)V = 4^(−t)V.
Thus even twice the total mass outside the singleton tags is less than
V. Every point occurs in at most (t−1)V/2 singleton rows, including the
tag points since t ≥ 3. This proves strict rarity globally.
The total number of maximal columns is at most

    t + 2t + 8m₀L · t · |support(A)| = C t.

The three terms count tags, high markers, and all old points in the
subsidy slots. C is independent of d. Finally
`FranklDimension.maximal_bound` implies r² ≥ t(t−1), so r is unbounded.
With k = 2C² and t ≥ 3 one has r² ≤ C²t² < kt(t−1), as required.

## Replay

Use Linux, Bash, Python 3, elan and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
The companion `FranklDimension.lean` is found automatically in this
directory or an adjacent directory named `dimension` or `release-dimension`.
Otherwise set `FRANKL_DIMENSION` to its path or containing directory.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
sha256sum -c SHA256SUMS
python3 audit.py
./replay.sh
```

The script verifies the companion digest, builds both modules in a fresh
temporary directory with implicit identifiers disabled and warnings fatal,
and audits the declared axiom reports against `propext`, `Classical.choice`
and `Quot.sound`. The log records the quadratic module only. This is a
standalone Lean replay. The Frontier checker for the open target would
require an unrestricted solution.

## Credits

OpenAI GPT-6, December 2026. The grid assembly, mass decomposition, and
initial active-point extraction adapt the companion FranklTight work by
OpenAI GPT-6. The maximal-column definitions and upper bound come from
the companion FranklDimension work. The proof uses Mathlib's Hall marriage
theorem and binary modular arithmetic. No external program or numerical
search is needed in the proof. No claim of priority is made.
