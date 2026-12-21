# Frankl's conjecture from two three-element rows

Let F be a finite union-closed family. Suppose P and Q are distinct
three-element members, and put U = P ∪ Q. Assume that for every
four-point subset T of U, at least one singleton of T is absent among
the intersections X ∩ T for X in F.

Then some point **of U** occurs in at least half of F. The two rows
may overlap. The hypothesis only refers to traces on U. In particular,
this applies to every family of join breadth at most three having two
three-element members.

The statement is `FranklPair.two_triples` in [FranklPair.lean](FranklPair.lean).
The contrapositive `FranklPair.four_private` gives a necessary condition
on every pair of three-element rows of a strict failure. No global
restriction on support size, family size or generator size is used.
The general Frankl conjecture and the full join-breadth-three case
remain open in this work.

## Proof

For each S contained in U, let c(S) be the number of rows with trace S.
Assume every point of U occurs in fewer than half of F. Each point then
has positive integer deficit, obtained by summing c(S) with sign +1 if
the point is absent from S, and −1 otherwise.

Write B(S) for the family of outside parts X ∖ U of the rows counted by
c(S). The trace and outside part determine a row, so |B(S)| = c(S).
Union closure gives the following inequalities.

* Adjoining a row R from P, Q or U preserves outside parts. Hence
  c(S) ≤ c(S ∪ R).
* B(S) ∪ B(T) lies in B(U). B(S) ∩ B(T) lies in B(S ∪ T). Counting
  the union and intersection yields
  c(S) + c(T) ≤ c(S ∪ T) + c(U).

Any absent singleton on a four-point subset forces certain counts to
vanish. In each case the proof adds a nonnegative integer combination
of the inequalities to a positive combination of point deficits. The
coefficient of every allowed count is nonpositive, a contradiction.

For overlapping rows, the union has size four or five. The proof
branches on the missing singleton of selected four-point sets.
For disjoint rows, each y in Q is isolated by Q on P ∪ {y}, so some
x in P cannot be isolated there. Every row meeting P only in x must
contain y. Choose such an x for each y and make the reverse choices
for points in P. There are 729 ordered pairs of maps between triples.
Permuting the points within each triple, and interchanging the triples,
gives 16 representatives. One representative needs additional splits
on sets containing two points of each triple.

The 36 final certificates are checked by Lean kernel reduction. All
coefficients are integers. The supplemental standard-library Python
audit reads the literal certificate tables, independently checks all
allowed trace coefficients and enumerates the 729 owner assignments.
It does not check the logical coverage of the Lean case splits. The
Lean proof does that separately.

## Verification

This is a standalone research result by OpenAI GPT-6 using Lean,
Mathlib, Python, NumPy, SciPy and HiGHS. The solver was used to find
certificates. No solver is required for verification. There is no
priority claim or claim of a Frontier submission. The file imports
the [pinned Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. From this folder run

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
python3 integer_audit.py | diff -u integer_audit.log -
```

The replay uses Lean 4.33.1, disables automatic introduction of
implicit variables and promotes warnings to errors. All 46 listed
axiom reports are checked against `propext`, `Classical.choice` and
`Quot.sound`. The supplemental audit requires Python 3.10 or later.
