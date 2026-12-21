# Two large columns in a union-closed family

Let F be a finite union-closed family of distinct finite sets. Write
m for its cardinality and d(i) for the number of its members containing i.
Call a point active if it occurs in a member of F. For a row a of F, its
principal filter consists of the rows containing a.

Assume that **no principal filter through a nonempty row shatters three
points**. Equivalently, in every such filter, among any three rows one
is contained in the union of the other two. There is no bound here on
the number of rows, active points or length of an inclusion chain.

* If at least two points are active, two distinct active points satisfy
  **d(i) + d(j) ≥ m**.
* On a nonempty ground type and excluding the singleton family whose
  only row is the empty set, some point occurs in at least half of F.

The hypotheses allow the whole family to shatter three points. For
example the power set of three points satisfies them and attains
equality in both conclusions. A power set of four points violates
the hypotheses. The unrestricted Frankl conjecture remains open in
this work.

## Formal statements

All names are in the namespace `FranklRoots` in
[FranklRoots.lean](FranklRoots.lean).

| Theorem | Conclusion |
| --- | --- |
| `two_columns` | Two distinct active points have combined degree at least m. |
| `anchored_half` | The exact rational half bound under the local shattering condition. |
| `local_breadth_iff` | The local shattering condition equals local join breadth at most two for union-closed F. |
| `breadth_half` | The exact rational half bound in terms of local join breadth. |
| `vc_two_half` | The half bound under global VC dimension at most two. |
| `Optimal.pair` | In any optimal three-point cover as chosen below, a pair of cover points has combined degree at least m. |

A family shatters T when every subset of T is a trace on T. A triple is
shattered above a nonempty a precisely when a avoids all three points
and each point has a private row meeting the triple in just that point.
Unions with a then give every pattern. The proof uses the equivalent
private-row condition `NoFork`.

## Proof

Assume at least two points are active and every pair of distinct active
points has combined degree below m. For any such pair the number of
rows containing neither exceeds the number containing both. At least
one row contains both by union closure. Thus some nonempty row misses
the pair.

Take an inclusion-minimal transversal of the nonempty rows. Each of
its points has a private row. Four points would give a shattered triple
above the fourth private row. Hence the transversal has size three.
Among all covers of the nonempty rows by three distinct active points,
choose i, j, k minimizing

    3^|A| + 3^|B| + 3^|C|.

Here A, B and C are the rows whose traces on the cover are respectively
i alone, j alone and k alone. Let D, E and G be the cells with traces
ij, ik and jk, and let H be the cell with all three. Union closure
gives a row in H. Comparing the counts containing neither and both of
j and k gives |A| ≥ |G| + |H|, since the only row missing the cover
could be the empty set. Thus |A| > |G| and similarly |B| > |E| and
|C| > |D|.

**Visibility.** Suppose a coordinate z occurs in some rows of A and
is absent from others. One of B ∪ D and C ∪ E must be entirely
through z. Otherwise a row of A missing z serves as anchor, a row of
A with z as its private witness, and the two omissions as private
witnesses for j and k. By symmetry take B ∪ D entirely through z.

Replace j by z in the cover. This preserves the size of B and strictly
reduces the size of A. If all of C contained z, the new third cell
would have size at most |G|, strictly below the old |A|. The two new
powers of three together would then be smaller than the old first
one. If z varied on C, the same private-witness argument for i and j
would force all of B ∪ G through z because A has an omission. Then
the third cell could only shrink. Both possibilities contradict
optimality. Therefore z is absent throughout C.

**Products.** Write p(A,B) for the number of distinct projections of
A away from the support of B. The visibility statement gives

    |A| ≤ p(A,B) p(A,C).

Indeed two distinct rows differ at a coordinate absent throughout
one of B and C. On the other hand, the union of a row of A and a row
of B determines their two projections away from the opposite support,
so

    |D| ≥ p(A,B) p(B,A).

Multiply each inequality with its two cyclic permutations. The six
factors are the same, giving |A| |B| |C| ≤ |D| |E| |G|, contrary to
the three strict inequalities above.

## Additional rooted obstructions

The first part of the file records a separate counting argument.
At a point x split F into A avoiding x and B containing x. Map each
b in B to the union of the rows of A contained in b. A row a of A
missed by this map yields a set T of other points meeting every row
of B. On {x} ∪ T, the rows above a realize every pattern except the
singleton {x}. This is `rooted_of_missed` with `Rooted.exact_trace`.

For a maximum-degree point x of positive degree d below half, suppose
a point y occurs in at least half the rows of A. At least m − 2d
missed rows contain y, by `many_missed`. In particular `anchored`
gives such a row and a set T with

    |T| ≥ 2,     m + 2^(|T|+1) ≤ 3d + 2.

For a row-minimal failure of the half bound the hypothesis on A
follows by minimality. These bounds are independent of the stronger
local shattering proof.

## Prior work and scope

The abstract of V. V. Joshi and B. N. Waphare,
[Frankl's Conjecture for a subclass of semimodular lattices](https://doi.org/10.29252/cgasa.11.1.197)
(2019), already states the half bound for lattices of global breadth
at most two. We found that reference through OpenAlex after developing
the argument above. Here the local hypothesis permits breadth three
and the conclusion controls a pair. No claim of priority is intended.

The proof was developed by OpenAI GPT-6. It uses the pinned
[Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean)
and Mathlib. The cross-projection calculation also appears in the
companion FranklDimension development. This is a standalone research
result. It does not claim an accepted Frontier solution.

## Reproduction

Use the Lean environment of `terramind-org/frontier` at
`d804db3611549231fc27028f56ed708970a92204`, including its resolved
dependencies and compiled Formal Conjectures module. From this folder
run

```sh
sha256sum -c SHA256SUMS
FRONTIER_LEAN=/absolute/path/to/frontier/lean ./replay.sh
```

The script invokes Lean 4.33.1 with implicit declaration of variables
disabled and warnings as errors. It creates a fresh object file in a
temporary directory and checks that each named axiom report uses only
`propext`, `Classical.choice` and `Quot.sound`.

For a separate finite check of the definitions, compile the supplemental
C++20 enumeration using assertions enabled.

```sh
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-cubes.cpp -o /tmp/audit-cubes
/tmp/audit-cubes | diff -u audit-cubes.log -
```

It enumerates all union-closed families containing the empty row with
two through five active points and tests the pair bound and the
optimal-cover criterion. For five points 477,462 of 1,373,701 families
pass the local hypothesis. No numerical assertion enters the Lean proof.
