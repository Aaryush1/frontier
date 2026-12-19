# Partial maps and triangle-free subgraphs

The graph below has uncountable chromatic cardinal, and each of its
triangle-free subgraphs has at most countable chromatic cardinal. Taking
r = 3 gives a counterexample to the pinned statement of Erdős 740.

## Attribution

The newer Formal Conjectures catalogue credits the earlier disproof
to Johan Land, with a graph of chromatic cardinal exactly ℵ₁. See
[PALOMAR-2026-12-07-000014](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000014&version=1).
The public description and mathematical comments of
[open-math-agents PR 18636](https://github.com/lefttosolve2/open-math-agents/pull/18636)
give the idea of using injective sequences with coinfinite range,
preserving reserved values during a diagonal construction, and
recovering common predecessors. We use a different class of vertices
and give the argument directly for that class. No proof code from
those sources was consulted. We need only a strict lower bound on
the chromatic cardinal and make no claim to determine its exact value.

## A graph on partial maps

Take all partial maps from the naturals to sets of naturals whose
support has infinite complement. Write S(s) for the support of s.
There is an arrow s → t if t retains all entries of s and some new
entry of t has value S(s). Forget directions to obtain the graph.
In particular the domains carry no auxiliary well orders.

Arrows are transitive. If u and v both point to t and S(u) = S(v),
then u = v, since each is the restriction of t to that common support.

## The diagonal argument

Given any proposed coloring c by naturals, begin with the empty map
s₀ and a bound b₀ = 0. At stage n choose an arrow sₙ → sₙ₊₁ which keeps
every position up to bₙ unchanged and has c(sₙ₊₁) = n whenever possible.
An extension is always available because a single free position beyond
the bound suffices to record S(sₙ). Choose bₙ₊₁ larger than both bₙ
and n at a position still empty in sₙ₊₁.

The union s of this chain has infinitely many empty positions, since
every bₙ₊₁ remains empty. It is an admissible arrow extension at every
stage. For k = c(s), the construction therefore gave c(sₖ₊₁) = k.
As sₖ₊₁ → s this is a monochromatic edge. Thus no countable coloring
is proper.

## Triangle-free subgraphs

Fix any triangle-free subgraph. A vertex with no incoming edge receives
color zero. At every other vertex t, choose an incoming neighbor u and
a new position i that records S(u). Color t by i+1.

If x → y were a monochromatic edge, x and y would both have chosen
the same position i. The entry there was preserved, so the two
chosen incoming neighbors have the same support. Each points to y
by transitivity in the ambient graph. They are equal, making a
triangle in the subgraph. Thus the coloring is proper.
