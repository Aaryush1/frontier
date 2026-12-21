# Intersecting generators in every avoiding family

`GraphCore.lean` imports `GraphProfiles`. It proves
`FranklGraph.nonstar_core`. Suppose a strict counterexample A has
generating members G. Fix any active point i and retain the generators
avoiding i. Discard those disjoint from every other retained generator.
Then the remaining generators are nonempty as a family and have no
point common to all of them. In particular there are at least three.

The proof strengthens the disjoint-block projection inequality. If all
non-isolated avoiding generators contain j, let H be the nonempty
generators avoiding both i and j, and h their number. These are
pairwise disjoint and also disjoint from Z, the union of the generators
avoiding i and containing j. There is at least one intersecting pair
among the generators avoiding i by `intersect_outside`, so Z is a member
containing j.

Write B for the members containing i. After dropping Z, the
distinguishable patterns in B are no more numerous than the members
containing i and j, by adjoining Z. Strict rarity means these are fewer
than the members missing both points. There are at most 2^h such members,
since they are unions of H.

Split B by the values on Z. In each class there are fewer than 2^h
members, so the entropy projection bound of `GraphProfiles` applies.
Projections deleting one block of H preserve the splitting. Summing
therefore gives a block whose deletion from B retains at least half as
many members. Adjoining that block gives witnesses to at least half
frequency throughout B. The same points reach at least half frequency
on the i-avoiding members, as each of these contains the whole block
or misses it altogether. This contradicts strict rarity.
