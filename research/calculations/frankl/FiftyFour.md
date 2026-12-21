# Frankl through 54 members or nine columns

`FranklDensity.lean` proves `FranklTrace.union_closed_54` with the exact pinned
half-frequency conclusion and an upper bound of 54 on the number of
members. It also proves `FranklTrace.union_closed_nine` for at most nine
different nonzero incidence columns, without a size limit. Either
hypothesis suffices. Both results are partial. The general conjecture
remains open.

This standalone file includes the earlier entropy, density, 50-member
and nine-column proofs. It imports the pinned `UnionClosed` module for
definitions. It never invokes the open statement or its known variants.

See the [reproduction instructions](README.md#reproduction) and [axiom reports](checked.txt).

## What changes after 50

Use the notation of the earlier 50-member notes. We have a separating
family containing ∅, with m members, d points, and every point occurring
at most M = floor((m−1)/2) times. We can restrict to m=51 or 53. For
an even size delete a minimum member and use rounding. For an odd size
without ∅ replace a minimum member by ∅.

The nine-column case forces d ≥ 10. The entropy estimate with six copies
of the empty member in the residual family rules out d=12. Larger d are
already excluded by 4d+1 < m.

### Rank packing

Suppose no triple occurs. Then the d+1 canonical members each have size
at least seven. If a rank-four member is in no rank-five or rank-six
member, its pairs occur in no other rank-four member. Thus there are at
most nine such isolated four-sets. Each five-set contains at most five
rank-four members. By the rank inequality on the family restricted to a
single six-set, that six-set contains at most 3+2f₅ rank-four members,
where fᵢ denotes the total number of members of rank i. It follows that

    f₄ ≤ 9 + 5 f₅ + (3+2 f₅) f₆.

The residual incidence budget gives f₅+2f₆ ≤ 5 and f₄ ≥ 35. The last
display now gives f₄ ≤ 34, a contradiction.

### Triple lifts

Choose a triple S and group members by their exterior part D outside S.
Write H for the members disjoint from S, h for its size, C for its union,
and t for the number of exterior parts outside H. For each D write j(D)
and p(D) for the number of singleton and pair traces. Every exterior part
has a full trace. Rarity and counting imply

    sum j(D) − sum p(D) ≥ 3+3t.

Suppose a triple D in H lifts to a canonical member D∪S. This member is
the largest one missing a point x of C. The only members of H missing x
are ∅ and D. Let mₓ be the total number of members missing x. Summing by
exterior parts E gives

    mₓ + 3 sum (j(E)−p(E)) ≤ 3h + 7t + 1.

Indeed the empty part contributes two, D at most eight, C zero, and
each remaining part in H at most three. A part outside H contributes
at most seven. These last bounds use j(E) ≤ p(E)+1, strengthened to
p(E) ≥ 3 if j(E)=3. Together with mₓ ≥ M+1 this yields

    3h ≥ M+9+2t.

If this fails, every proper triple in H has a residual full lift. Write
f for the number of residual full lifts over nonempty H, and u for the
total of |D|−3 over nonempty proper D in H. Then h ≤ u+f+2.

Write a for the total singleton traces over H. Counting over exterior
parts outside H first and then over H gives

    6+2t ≤ a ≤ p+h+1,

where p counts the pair traces over H away from C. They all survive the
canonical deletion and each has size at least five. Write q for the
number of surviving full lifts with exterior part outside H. We have
h+t+1 ≤ q+f+d, and each of those q rows has size at least four. They
are disjoint from the p rows. These facts give a second residual
incidence inequality with an additional 2p+q on the lower-bound side.

The arithmetic lemma `forbidden_count54` combines these bounds with
the earlier incidence bounds and strict rarity. Its proof divides
into m=51 or 53 and d=10 or 11, using exact integer arithmetic in Lean.

## Context

This extends our local Lean proof of the pinned 50-member variant.
Stronger special cases have been studied mathematically, and there is
no priority or record claim. Earlier arguments draw on Falgas-Ravry,
Gilmer, Sawin, Boppana and the public Long Mathematics draft
[Which points can occur outside the support of a triple’s disjoint members?](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/feedback/triple-support.md).
For details of those parts see the earlier 50-member and nine-column
notes. All inequalities used here are proved in the file.
