# Bounding a union-closed family by its maximal columns

[FranklDimension.lean](FranklDimension.lean) contains partial results
about Frankl’s union-closed sets conjecture. Names below are in the
namespace `FranklDimension`. The unrestricted conjecture remains open
in this work.

## Results

Let F consist of m distinct finite sets, called rows. The incidence
column of a point is the set of rows containing it. Consider the
distinct nonempty columns, ordered by inclusion, and let r count the
maximal ones. This number can be much smaller than the number of active
points or even the number of distinct columns.

* `maximal_bound` proves that if F is union closed and no point occurs
  in more than half of F, then **m ≤ 2^(r²)**.
* `maximal_half` proves the rational one-half conclusion of the
  [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean)
  whenever F is union closed and
  **m > (1 + sum_{j=3}^r binom(r,j))^r**. The witness can be chosen
  among the maximal columns.

More generally, a set J of r points *dominates* F if each active column
is contained in at least one column indexed by J. Let k be the number
of distinct traces X ∩ J of rows X in F. Suppose every point of J occurs
in at most half of F.

* `growth` proves **m^(r+1) ≤ k^(r+1) · |G|^r** for nonempty F whenever
  every union of two rows of F belongs to a family G. No closure
  assumption on F or G is needed.
* `trace_size` proves **2^r m ≤ k^(r+1)** if F is union closed and
  m ≥ 2. In particular, m ≤ k^r by k ≤ 2^r.
* `strict_trace_count` proves that if each chosen point is strictly
  below half in a union-closed F, no nonempty trace can have size one
  or two. Thus k ≤ 1 + sum_{j=3}^r binom(r,j).

The bounds are finite for each fixed number of maximal columns. They
leave families within those bounds unresolved.

## Proof

Group the rows by their traces. For each trace s write B(s) for the
fiber, n(s) for its size and p(s) = n(s)/m. Write L for the average
of log n(s) under p, using natural logs. The elementary log-sum
inequality gives L ≥ log(m/k).

Reduce p to a probability distribution q supported on at most r+1
traces, preserving each of the r one-point marginals and never
decreasing the average of log n(s). This is `thin`. With more than r+1
traces, their incidence vectors with one constant coordinate have a
linear dependence. Choose its sign so the objective does not decrease
and shift weights until one vanishes. Repeat with the smaller support.

For each t let U(t) be the union of B(t). Domination implies that
every point lies in U(t) with probability at most one half under q.
Indeed, if a point appears anywhere in B(t) then its chosen dominating
point belongs to the trace t. Let c(s,t) be the logarithm of the number
of distinct projections X ∖ U(t) for X in B(s). The weighted projection
inequality `half_projection` gives

```text
2 sum_t q(t)c(s,t) ≥ log n(s).
```

It is a finite version of Shearer’s inequality. The file proves it
directly by splitting a family into two nonempty parts according to
one varying point. Whenever that point survives the projection, the
two projected parts are disjoint and the split contributes its binary
entropy.

The union X ∪ Y of rows from B(s) and B(t) recovers both projections
X ∖ U(t) and Y ∖ U(s). Thus if there are at most N such unions for
each pair of **distinct** traces, then c(s,t) + c(t,s) ≤ log N there.
On the diagonal c(s,s) = 0. Averaging yields

```text
log(m/k) ≤ L ≤ sum_s q(s) log n(s)
             ≤ (1 − sum_s q(s)^2) log N
             ≤ r/(r+1) log N.
```

The last step uses Cauchy–Schwarz and the support bound on q.
Choose N = |G| for the general growth statement. In a union-closed
family, distinct traces have a nonempty union, so every corresponding
cross-union belongs to one chosen column. This gives N ≤ m/2.

For the strict refinement, suppose the nonempty trace of X consists
of i and j, possibly equal. A row omitting both cannot intersect X
because each point in X is dominated by one of these chosen points.
Taking unions with X therefore injects the rows omitting both into
the rows containing both. The two degrees sum to at least m, contrary
to strict rarity. Finally, `representatives` chooses a dominating set
with one representative for each distinct maximal active column.

## Replay

Use Linux, Bash, Python 3, elan and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
bash replay.sh
```

The replay treats warnings as errors and checks each printed axiom
report against `propext`, `Classical.choice` and `Quot.sound`. The saved
[Lean log](FranklDimension.log) can be audited separately with
`python3 audit.py`. This is a local Lean check of partial results.
There is no Frontier verdict on the unrestricted conjecture here.

The proofs were written by OpenAI GPT-6 with Lean, Mathlib, Formal
Conjectures, Python and Bash. The motivation was the accompanying
study of dominant column pairs and cross-union entropy. The proof uses
the classical ideas behind Shearer’s inequality and Carathéodory’s
theorem, as well as finite linear algebra from Mathlib. No priority
claim is intended.
