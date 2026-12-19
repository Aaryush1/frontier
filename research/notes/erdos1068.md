# A graph of chromatic cardinal ℵ₁ without infinite connectivity

The construction excludes infinitely connected induced subgraphs of
any cardinality. The pinned question asks for a countable one.

## Attribution

[JenW1N’s disproof](https://conjectures.io/results/d5e35e41-6e20-43fa-8e9a-acead5e2bd48)
is credited in [open-math-agents PR 6568](https://github.com/lefttosolve2/open-math-agents/pull/6568).
See also [Mira Leung’s formalization](https://github.com/miraleung/formal-conjectures-proofs/tree/e9d5fe02a609187db84fd7e2d27c0199b09d4fd0/erdos-1068)
and [Formal Conjectures PR 9143](https://github.com/google-deepmind/formal-conjectures/pull/9143).
We reconstructed the construction with guidance from the public
README, section headings and theorem names and signatures in Leung’s
work, including the use of child cones and word prefixes. We did not
consult proof bodies. The Lean argument here was written afresh.

## The graph

A letter is an infinite binary sequence. A word is a finite list of
letters. Let T be the tree of all sequences of words whose lengths are
countable ordinals, ordered by initial segment. The child ts of t is
obtained by appending the word s. Write C(t) for all vertices at nodes
extending t, including t itself.

A vertex is a pair (t,b), with b an infinite sequence of letters. There
are continuum many possible labels b. Each level of the tree has at
most continuum many nodes, and there are ℵ₁ levels. Thus each C(t)
has cardinality exactly the continuum. Fix a bijection between letters
and C(t) for each t.

From x = (t,b), draw one edge for every natural n. Let s be the length-n
prefix of b. Using the bijection for C(ts), let b(n) specify the target
in that cone. Every edge increases the height in its chosen orientation,
so heights give an ℵ₁-coloring.

## The lower bound

Given a coloring by naturals, successively pass to subcones, at step n
removing color n when possible. A countable increasing sequence in T
has an upper bound given by its union. The cone at that upper bound,
say C(t), has the property that every color occurring in it occurs in
every subcone.

Choose b recursively. When choosing b(n), the first n letters already
specify the target cone and this cone contains a vertex of color n if
n occurs in C(t). Choose b(n) to target one such vertex when possible.
The color of (t,b) now gives a monochromatic edge. This excludes every
countable coloring.

## Finite cuts

Suppose an induced graph on W were infinitely connected. For any
partition of W separating two given vertices and any finite set F
avoiding them, some crossing edge avoids F. Indeed the infinitely many
pairwise internally disjoint paths cannot all meet F. This also implies
that each vertex has at least two neighbors in W.

Choose x = (t,b) of minimal height in W. Then W lies in C(t), since
any edge exiting that cone would lead to a node of smaller height.
There is no other vertex at t in W. To see this, fix k and partition
the cone by the first k letters of b. At t, put all vertices whose own
labels begin with that prefix on the first side. Below t, put exactly
the child cones whose child words begin with that prefix on the first
side. Every crossing edge has an endpoint among the first k targets of
x. In fact different child cones have no edges between them, and from
a base vertex matching the prefix, only its first k edges can leave
the first side. These targets agree with those of x because only the
first k letters are used. A base vertex on the other side cannot reach
a child word matching the prefix. This finite cut contradicts infinite
connectivity as soon as k distinguishes two base labels in W.

Finally, any two neighbors of x in W must belong to one child cone,
since distinct child cones are disconnected in W after removing x.
But x has at most one neighbor in each child cone by construction.
This contradicts its required degree.
