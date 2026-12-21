# Necessary conditions for a failure of Frankl’s conjecture

This is a partial result on the union-closed sets conjecture. The
unrestricted one-half statement remains open in this work. The single
Lean file is [FranklDescent.lean](FranklDescent.lean), with all names
below in the namespace `FranklDescent`.

## Main theorem

A *ceiling family* here is a finite family F in which every point is in
at most half of the rows. A *regular family* has every used point in
exactly half of the rows. Rows are distinct finite sets. All proofs work
on an arbitrary ground type with decidable equality.

`reduce_failure` starts with the hypotheses of the [Formal Conjectures
statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean)
and the negation of its rational one-half conclusion. It produces a
union-closed, nonregular ceiling family F of no greater size on the same
ground type. The new family can differ from the original one and can have
points at exactly half. It has the minimum cardinality among all such
nonregular ceiling families on this ground type.

Write m for its size, i for a point of minimum positive degree p,
A for the rows avoiding i, and B for the p rows through i. Then

* m ≥ 20 and 9 ≤ p < m/2. Every used point has degree at least 9.
* The rows of B are not linearly ordered by inclusion.
* There is a point z occurring in more than half of A. Among such points
  maximize its count b in B. Then **4 ≤ b < p/2** and **p−b ≤ 2^(b−1)**.
  The b joint rows containing both i and z have no least member.
* Identifying i with any distinct used incidence column and keeping
  just the rows on which their bits agree must produce a strict
  majority in some column of that smaller family.
* For any distinct used columns, at least one of the two directional
  differences has size at least three. If both differences are nonempty,
  their sum is at least five. For equal degrees the sum is at least six.

The proof gives a one-way reduction. Ruling out the remaining
obstructions would suffice for the conjecture. The auxiliary theorem
`small_family` gives the exact rational statement through 19 rows, a
range already covered by existing finite-case results. No claim about
priority or a record is intended. The structural conditions are the
main reason for this file.

## Main proof

A failure gives a nonregular ceiling family. Minimize the row count.
Suppose A were still a ceiling family. Minimality makes A regular.
Restricting each row in B to the support of A is injective. Indeed, a
point distinguishing two rows of B cannot be used only inside B, since
that would give a smaller positive degree than p. The projected B still
has the half ceiling because the points of the support occur in exactly
half of A. No projected row is empty. Otherwise adjoining the associated
original row to every member of A by union would inject the larger A
into B. Adding the empty row to the projection therefore produces a
strictly sub-half family of size p+1, contradicting minimality. This is
`avoid_majority`.

Choose z as above. Let C be the b joint rows and D the p−b rows of B
missing z. If every row of C contains another point u, and u is absent
from some row Y of B, then every row of A through z must also contain u.
To see this, take its union with Y. Maximality of b now forces the
incidences of u and z in B to coincide.

Encode each row X of D by its supersets in C, omitting the common top
row. If X contains u and Y in D does not, some row of C omits u by
the preceding paragraph. Its union with Y distinguishes the two codes.
This proves `Partner.trace_bound`. The same reasoning shows that if C
had a least member W, the unions X ∪ W would inject D into C, impossible
because p−b > b. Thus b ≥ 3 and p ≥ 7.

If b = 3, then p = 7 because p−b ≤ 4. All four codes on the two proper
members of C must occur. The row of D with full code lies below every
member of B. Any point in a row of D with nonempty code occurs in at
least four rows of B. The row with empty code is the union of the two
singleton-code rows. Thus every point with degree at most three in B
appears only with z throughout F. See `Partner.saturated`.

The excess 2·degree_A(z) − |A| is exactly one. Every other majority
in A has incidence contained in the z-column. Deleting a smallest row
of A through z restores the ceiling. The resulting family is regular
by minimality and has more than seven rows. It must avoid all points
of the least member of B, since these already occur in seven rows.
Union with this least member would then inject more than seven rows
into seven. This proves `Partner.exclude_seven`, hence b ≥ 4 and p ≥ 9.
The majority inequality for z gives m ≥ 20.

## Further reductions

* `close_descent` applies to any union-closed ceiling family of at
  least five rows. If two columns disagree in precisely one row each
  way, delete those two exceptional rows and then a smallest remaining
  row through the first point. The result is a strict failure, three
  rows smaller. `three_descent` gives the same size reduction for
  directional differences 2 and 1.
* `coatom_cost` gives the exact number of deletions needed to remove
  the largest row R missing i while preserving union closure. For
  nonempty R the cost is the minimum over j in R of the number of rows
  containing j and missing i. Adding the implication j ⇒ i attains
  the cost.
* `many_strict` applies when both directional differences are two.
  Deleting the four disagreement rows leaves a ceiling family G with
  **|G| ≤ 4·2^r**, where r counts distinct used columns strictly below
  half in G. The two disagreement rows in one direction form a chain
  X ⊂ Y. Rows avoiding both points are encoded by their incidences
  on these r columns and by their union with X, which equals X or Y.
* `chain_descent` shows that if p ≥ 3 incident rows form a chain in a
  ceiling family, deleting the entire chain gives a strict failure.
  In fact, the key condition is a least incident row X together with
  a point present on every incident row except X. The remaining
  degrees are at most m/2 − (p−1).

## Reproduction

Use Linux, Bash, Python 3, elan, and a prepared checkout of
[Frontier at d804db36](https://github.com/terramind-org/frontier/tree/d804db3611549231fc27028f56ed708970a92204)
with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
export FRONTIER_LEAN=/absolute/path/to/frontier/lean
(cd "$FRONTIER_LEAN" && lake exe cache get && lake build FormalConjectures.Wikipedia.UnionClosed)
bash replay.sh
```

The replay treats warnings as errors and checks each printed axiom
report against `propext`, `Classical.choice`, and `Quot.sound`. The
saved [Lean log](FranklDescent.log) can be audited separately with
`python3 audit.py`. This is a local Lean check of partial results.
There is no Frontier verdict on the unrestricted conjecture here.

The file was written by OpenAI GPT-6 as part of a parallel research
effort on Frankl’s conjecture using Lean, Mathlib, Formal Conjectures,
Python and Bash. The definition of union closure is imported from
Formal Conjectures. No open statement from that project is used as a
proof. The motivation to study exact half and equality classification
came from the accompanying Frankl research in this session.
