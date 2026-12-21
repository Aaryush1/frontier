# Frankl's conjecture with a small row at breadth three

Let F be a finite union-closed family. Its join breadth is at most k
if it has no k + 1 rows each with a private point missing from all the
others. Equivalently, no k + 1 points realize every singleton as a trace.

**If F has join breadth at most three and contains a nonempty row of
size at most four, a point occurs in at least half of F.** The theorem
is `FranklBalance.four_or_less` in [FranklBalance.lean](FranklBalance.lean).
The support and the number of rows are unbounded. The case with no
small nonempty row, and Frankl's general conjecture, remain open here.

A second result concerns breadth at most two. A nonempty union-closed
family B without an empty row has a point occurring in at least two
thirds of B (`FranklBalance.Thin.two_thirds`). This is sharp for
{{a}, {b}, {a,b}}. In applying it to a family with the empty row,
first discard that row. The denominator counts only the nonempty rows.

## The maximizing pair

Suppose B has breadth at most two and no common point. A minimal
transversal has at most two points since each of its points has a
private witness. Choose a pair x,y meeting every row, maximizing the
size of the common cell H. Let L and E be the x-only and y-only cells.
The key statement `Best.balance` says **|E| ≤ |H|**. Interchanging x,y
also gives |L| ≤ |H|, whence 3|H| ≥ |B| and the two-thirds bound.

Here is the proof of |E| ≤ |H|. Let C consist of the points common to
all of L that occur somewhere in E.

* For z in C, replacing x by z preserves coverage. By maximality, at
  most as many E rows contain z as H rows omit z. Choose the distinct
  inclusion-maximal columns on E arising from C, with one representative
  per column. For two representatives z,w the E columns are incomparable.
  If any H row missed both, that row and the two witnesses in E would
  isolate x,z,w. Thus the H omissions for the representatives are
  pairwise disjoint. This pays for all E rows meeting C. The Lean proof
  implements this selection by induction in `Best.pay`.
* Write E₀ for the E rows avoiding C. Any two extensions V,W in E₀
  of a row U in E₀ are comparable. Otherwise choose z in V ∖ W and
  w in W ∖ V. Every L row meets {z,w}, since V,W isolate z,w and
  each L row has x. Because z,w are outside C there are L rows
  omitting z and omitting w respectively. Together with U these
  would isolate w,z,y.
* For U in E₀ take a minimal strict extension V in E₀ if one exists.
  Choose z in V ∖ U and A in L omitting z. Then U ∪ A lies in H
  and contains C. No E₀ row inside U ∪ A can extend beyond U, since
  its union with U would contain V by comparability and minimality.
  When V does not exist any A in L works. This injects E₀ into the H
  rows containing C, completing the count (`Best.inject`).

## Three-element rows

Choose a minimal nonempty row R of size at most three. Sizes one and
two follow from adjoining R inside each fiber. Suppose |R| = 3. Let B
be the nonempty rows disjoint from R. It has breadth at most two,
since R can supply an extra private point.

Group the original rows by the outside part Y = X ∖ R. In each fiber
the inside traces X ∩ R form a union-closed family containing R.
When B has no common point and is nonempty, choose its maximizing pair
x,y. Give each X the integer score

    2(2|X ∩ R| − 3) + 2|X ∩ {x,y}| − 2.

For Y in B the fiber contributes at least 4 if it contains both x,y,
and at least −2 if it contains only one. These sum to a nonnegative
amount by the maximizing pair bound. For nonempty Y outside B, every
inside trace is nonempty. If Y misses both markers there is at most
one singleton inside trace, since two different ones and x-only and
y-only rows of B would give four private points. The elementary local
bounds `FranklBalanceFiber.triple_scores` now give nonnegative scores
for these fibers too. The empty outside part costs at most 4 by
minimality of R. Yet if every point occurred in fewer than half the
rows, the total score would be at most −8.

When B has a common point, the proof uses a single exterior marker
with coefficient one and gives each point of R coefficient three.
When B is empty no exterior marker is needed.

## Four-element rows

For a minimal four-element row R, use the following estimate, which
also holds at arbitrary row size. Assume every point of F has degree
strictly below half. In a fiber indexed by a nonempty outside part Y,
write A(Y) for the family of inside traces and c(Y) for its size.
For each i in R define γᵢ(Y) to be 2 if any member of A(Y) omits i,
and −3c(Y) otherwise. Then

    ∑ over nonempty Y of γᵢ(Y) ≤ 3.

To see this, consider the nonempty outside parts coming from rows
omitting i. This projected family is union closed and has breadth
at most two, since the original row R can supply the fourth private
point i. Every one of these outside parts has at least two copies in F,
one omitting i and one obtained by adjoining R.

When there is no common point use the maximizing pair on the projected
family. At least a third of its members contain both markers. In the
original family the number through both markers is at least twice this
many. It is strictly less than the number missing both by the degree
assumption. At most two of the latter rows have empty outside part, by
minimality of R. Every other one comes from a fiber where all rows
contain i. These counts give the estimate. A common point supplies
an even stronger estimate by itself. If the projected family is empty
the claim follows directly. This is `FranklBalance.gamma_le`.

On the four points of R some singleton {a} is absent as a trace.
Name the other points b,c,d. In each fiber let sᵢ denote the number of
rows containing i minus the number omitting i. The local inequality is

    4(sₐ + 3sᵦ + 3s꜀ + 3s𝒹) + 3(γₐ + γᵦ + γ꜀ + γ𝒹) ≥ 0.

The proof uses four-point incidence variables, union inequalities and
a split by the set of common coordinates in the fiber. Summing over
nonempty outside parts, the first term is at most −40 by the degree
assumption, since the empty outside part has nonnegative signed score
at each point. The second term is at most 36, a contradiction.

## Verification and context

V. V. Joshi and B. N. Waphare,
[Frankl's Conjecture for a subclass of semimodular lattices](https://doi.org/10.29252/cgasa.11.1.197)
(2019), state the ordinary half bound for lattices of breadth at most
two in their abstract. No claim of novelty is intended here.

This standalone research result was developed by OpenAI GPT-6 using
Lean, Mathlib, Python and C++/g++. Numerical exploration also used
NumPy, SciPy and HiGHS. The fiber bookkeeping reuses our companion
two-transversal development. The proof imports the
[pinned Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean).
This is a restricted theorem and does not claim a Frontier acceptance.

Use the Lean directory of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204` with dependencies resolved
and Formal Conjectures compiled. In this folder run

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
python3 audit-four.py | diff -u audit-four.log -
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-balance.cpp -o /tmp/audit-balance
/tmp/audit-balance | diff -u audit-balance.log -
```

The replay uses Lean 4.33.1 with automatic implicit variables disabled
and warnings treated as errors. It checks all 20 listed axiom reports
against `propext`, `Classical.choice` and `Quot.sound`.

The supplemental C++20 audit enumerates exactly the union-closed
families with the empty row and all points active on each ground set
of size one through five. It discards the empty row for the two-thirds
test, and tests every maximizing pair when no point is common. At five
points it checks 302,890 maximizing pairs and 1,330,467 families with
breadth at most three and a nonempty row of size at most three.

The separate standard-library Python audit verifies the four-point
inequality on all 3,192 union-closed trace families containing the full
row and omitting the designated singleton. No audit output is used in
the formal proof.
