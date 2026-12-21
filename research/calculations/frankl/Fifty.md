# Verified Frankl case through 50 rows

`FranklDensity.lean` proves `FranklTrace.family_card`. Its hypotheses and
conclusion match the pinned `UnionClosed.union_closed.variants.family_card`
declaration, which is marked as a solved variant. The new proof does not
invoke that declaration. In particular it never invokes the unproved
general `UnionClosed.union_closed` statement. The unrestricted conjecture
remains open.

The argument shares the entropy and density proof in [FranklDensity.lean](FranklDensity.lean). See [reproduction instructions](README.md#reproduction) and the [axiom reports](checked.txt).

## Argument

Add the empty member and retain one copy of each nonzero incidence column.
Use m for the resulting number of members and d for the number of columns.
In a strict counterexample every column has degree at most floor((m−1)/2).
From the earlier entropy and separating-family argument, d ≥ 7 and
4d+1 < m. Remove the largest member and the d maximal members each avoiding
one specified point. The remaining family B has every column degree at most
R = floor((m−1)/2)−d. All nonempty members have size at least three.
If m ≤ 49, counting the incidences of B forces a triple S.

For each member keep its part D outside S. Write h for the number of
different D which are themselves members, and t for the number which are
not. The former are the members disjoint from S. Let C be their union,
and c = |C|. Every base D admits the full trace S. For each point x of
the triple, strictly more members avoid the other two points than contain
both. Union with S therefore identifies two distinct rows avoiding them.
They differ only in x, so union with C produces C ∪ {x}. The entire
three-dimensional cube over C now follows.

At each base the number of singleton traces exceeds the number of pair
traces by at most one. At the empty base and at C the excess is zero.
Compare this with the total frequency of S and write a for the number of
singleton traces over bases which are members. We get

    h ≥ 5 + 2t,            a + h + 2t ≥ floor((m−1)/2) + 2.

Let f count residual full-trace rows with a nonempty exterior base which
is itself a member. At most c+1 of the h full lifts over member bases
can have been removed, giving h ≤ f+c+2. Write u for the sum of |D|−3
over proper, nonempty members D disjoint from S. Counting the remaining
rows on C, and then on all points, gives

    3(h+a+f) + 4c + u ≤ cR + 15,
    3(m−d−2) + 4c + a + 3f + u + b ≤ dR + 12.

Here b = c−1 when c+3 < d, and b = 0 otherwise. The extra term follows
by projecting on C ∪ S. If any nonempty residual member has fewer than
three points there, it misses a triple point and contains a point outside
C ∪ S. This forces a surviving row consisting of C and the other two
triple points. Otherwise dropping the outside columns saves enough
incidence capacity.

The proper nonempty disjoint members satisfy u ≥ 1 if h ≥ 7, and u ≥ 4
if h ≥ 9 and c ≥ 8. In the second case a putative excess ≤ 3 gives at
most three members larger than triples. If all three occur they are all
four-sets, and each has to contain all triples by union closure. This is
impossible for three distinct four-sets. With at most two larger members,
at least five triples remain. Fixing one triple, the unions with all the
others cannot coincide, since the intersections on that fixed triple
would inject into one rank of its power set. With just two larger members,
both would thus contain every triple and would coincide.

These integer inequalities are incompatible for m ≤ 49, as Lean verifies
by splitting over 7 ≤ d ≤ 11. To cover 49-member families lacking ∅,
replace a minimum-size member by ∅. For 50 members, delete a minimum-size
member and round half of 49 up to 25.

## Attribution and scope

The pinned file describes the 50-member case as a known consequence of
Roberts–Simpson and Vučković–Živković. The separating reduction follows
Falgas-Ravry. The independent entropy argument draws on Gilmer, Sawin and
Boppana. The pure/impure fibre budget and the observation about the cube
above C follow the public Long Mathematics draft
[Which points can occur outside the support of a triple’s disjoint members?](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/feedback/triple-support.md).
All proof steps used here were formalized locally. This presents no claim
of priority or record size.
