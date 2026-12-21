# Two dominant columns in a union-closed family

[FranklStar.lean](FranklStar.lean) contains partial results about
Frankl’s union-closed sets conjecture. The unrestricted conjecture
remains open in this work. Names below belong to the namespace
`FranklDescent`. This file imports the accompanying `FranklDescent.lean`.

## What follows from a failure

Write F for the original family of m distinct rows and d(u) for the
number of rows containing u. The incidence column of u is the set of
those rows. Choose i maximizing d(i), then z maximizing d(z) among
points appearing in at least one row avoiding i.

Split F into four blocks.

| Block | i in row | z in row |
|---|---|---|
| A | no | no |
| C | yes | yes |
| D | yes | no |
| E | no | yes |

Write a = |A| and b = |C|. The theorem `dominant_obstruction` starts
with the exact negation of the rational half-bound conclusion in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean).
It finds i and z satisfying the two maximizing conditions and proves
all the following facts in the original family.

* D and E are both nonempty. The joint rows C have no least member.
* **6 ≤ b < a**. Equivalently, b ≥ 6 and d(i) + d(z) < m.
* Some row of C omits two used points with distinct incidence columns.
* The following bound limits the possible deficit a − b.

```text
a + sum_{k=2}^{b−3} binom(b−3,k) ≤ 1 + sum_{k=3}^{b−1} binom(b−1,k).
```

For example, a joint degree of six forces 7 ≤ a ≤ 13. These claims
require neither separation nor a minimum-size counterexample. They
do not rule out all possible values of a and b.

## Sufficient conditions for one half

The two columns i and z are called dominant here if every point
appearing in a row outside the i-column and in a row outside the
z-column has degree at most min(d(i), d(z)). The two rows witnessing
this condition may differ. The two maximizing conditions above imply
dominance. In the following result, assume dominance and that D and E
are nonempty.

`Dominant.least_sum` and `Dominant.class_sum` prove **d(i) + d(z) ≥ m**
if either condition holds.

* C has a least row under inclusion.
* Every row of C omits at most one distinct used incidence column.
  Several points may represent that same column.

Thus at least one of i and z attains the desired one-half bound.
`dominant_half` states the rational conclusion directly for a least
row or for joint rows omitting at most one used point.

For a family in which all degrees are at most half, two distinct
half-columns with joint degree at most two force m = 4 or m = 8
(`small_joint_size`). The same two sizes are forced when every joint
row omits at most one used point (`sparse_joint_size`).

If all used columns are distinct and all are at exactly half, then
for m other than 4 and 8 every pair of distinct used points belongs
simultaneously to at least n rows, where n is the number of used points
(`regular_joint`). In addition to the top and the n−2 rows omitting
one outsider, one more joint row must omit two outsiders.

## Proof of the sparse case

Assume that each joint row omits at most one used point. No distinct
points can be omitted together by a row of D and also together by a
row of E, since the union belongs to C. Remove the top row from each
of D and E, leaving D′ and E′. Put n = min(|D′|, |E′|), and write
p(u), q(u), e(u) for the degrees in D′, E′ and A.

For u appearing in A, or appearing in both D′ and E′, both removed
tops contain u. In the former case this follows by taking unions with
the A-row. At least b−1 joint rows contain u. Dominance now gives

```text
p(u) + q(u) + e(u) ≤ n.
```

Suppose e(u) ≥ 2. Exchange D and E if necessary so that 2p(u) < n.
Let L consist of the points v distinct from u that appear in E′ and
are omitted along with u by some row of E′.

Every D′-row missing v in L must contain u. Thus v occurs on D′, and
q(v) ≤ |D′| − p(v) ≤ p(u). Any two different v,w in L are omitted
together by some E′-row because q(v) + q(w) < |E′|. The sets of
D′-rows omitting each v in L are consequently disjoint, and all these
rows contain u. This yields

```text
sum_{v in L} q(v) ≤ sum_{v in L} (|D′| − p(v)) ≤ p(u).
```

Among the E′-rows omitting u, all but at most one meet L. Indeed, any
two distinct such rows differ at some point in L. Therefore
|E′| − q(u) ≤ 1 + p(u), contradicting e(u) ≥ 2. This is the core of
`cross_count` and `Square.sparse_degree`.

In a union-closed family with all degrees at most one, any nonempty
row must be the top. Thus a ≤ 2. If a > b then C has just one row,
which is a least row. For a least joint row W, every u appearing in A
is absent from W. To see this, dominance gives a row containing i
but not u, and another containing z but not u. Their union is in C
and omits u. Therefore taking unions with W injects A into C and a ≤ b.
Finally, the map replacing each point by its incidence column preserves
the number of rows and the degrees, giving the statement about distinct
columns.

## Proof of the code bound

Encode each row X of A by the joint rows that do not contain X.
The common top never occurs in this code. If u belongs to X, some
joint row misses u by dominance. Let W be the largest such joint row.
A row Y of F misses u exactly when Y is contained in W, by union
closure. Consequently W determines the whole incidence column of u.
These records distinguish the codes of distinct rows in A.

Every nonempty row in a strict counterexample uses at least three
distinct columns. If all its points belonged to just one or two
columns, taking unions with this row would inject the rows avoiding
both columns into the joint rows. The two degrees would then sum to
at least m. Thus, apart from the possible empty row, each code has
size at least three. This gives the right side of the displayed
binomial bound.

The sparse-case result supplies a joint row W missing two points
with distinct columns. Taking its union with a row distinguishing
these points gives another proper joint row V strictly containing W.
A code containing V must also contain W. Of the possible codes counted
on the right, exactly the sum on the left contain V but omit W.
Subtracting these forbidden codes rules out b = 5. The earlier code
bound already rules out b below five.

## Replay

Use Linux, Bash, Python 3, elan and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
export FRANKL_DESCENT=/absolute/path/to/FranklDescent.lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
bash replay.sh
```

The replay checks the exact imported source digest, compiles both
sources in a temporary directory with warnings as errors, and checks
each printed axiom report against `propext`, `Classical.choice` and
`Quot.sound`. The saved [log](FranklStar.log) can be audited separately
with `python3 audit.py`. This is a local Lean check of partial results.
No Frontier verdict on the unrestricted conjecture is claimed.

These proofs were written by OpenAI GPT-6 with Lean, Mathlib, Formal
Conjectures, Bash and Python as part of a parallel research effort
on Frankl’s conjecture. The study of balanced families was motivated
by the accompanying work on regularization. The file uses no open
theorem from Formal Conjectures as a premise. No priority claim is
intended.
