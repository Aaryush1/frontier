# Sparse obstructions to 3-colorability

Let a graph on n vertices have minimum degree δ. If d is a natural
number with dδ > 6n, then any failure of 3-colorability can be witnessed
by at most 32ᵈ n directed edges. In an edge-critical 4-chromatic graph
this gives δ ≤ 2 · 32ᵈ. In particular, for each fixed c > 0, the
condition δ ≥ cn cannot hold for arbitrarily large 4-critical graphs.

## Attribution

The earlier disproof by EthanYang is recorded at
[Conjectures.io](https://conjectures.io/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8).
The public mathematical outline in
[open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1032.erdos_1032.lean)
provided the idea of branching on assignments that remove many choices
and finding small witnesses on two-choice systems. No proof code was
consulted. We use the following majority and maximal-forcing arguments.

## Two-choice systems

Give every vertex a list of at most two colors. If coloring is
impossible, restrict to an inclusion-minimal infeasible vertex set T.
Pin a vertex v to one of its colors. Some set of at most n edges rules
out this pinning. To see this, suppose every set of at most n edges is
consistent with it. Choose A ⊆ T of largest size whose values are
forced by a set F of strictly fewer than |A| edges together with the
pinning. At least {v} works. The complement T ∖ A is colorable by
minimality, and combining that coloring with the forced values gives a
list assignment to T. A violated edge must meet A. Adding it to F
either contradicts consistency, if both ends are forced, or forces the
new endpoint to its only remaining option. In the latter case A could
be enlarged. This rules out the pinning, and taking the union over both
options gives at most 2n edges. The recursion uses the relaxed bound
8n.

Suppose, in addition, that certain vertices have singleton lists. At
most two of these designated vertices are needed, together with the
undesignated vertices, to retain infeasibility. Otherwise choose a
minimal required set with at least three designated vertices. Find
three colorings, each omitting a different one. At any vertex at least
two colorings are present and agree there, since a missing value can
occur only at a singleton vertex. Take these majority values. Any
edge has one coloring witnessing both majorities and is therefore
proper, a contradiction.

## Preprocessing three-choice systems

Write M for the sum of the list sizes. We prove the certificate bound
32ᵈ n whenever 2M < dδ by induction on d. An empty list needs no
edges, so assume all lists nonempty.

At a vertex with all three choices, call a color heavy if its
assignment would remove at least δ/2 entries from neighbor lists.
If a neighbor has a singleton list, remove that neighbor's color from
the vertex and record their edge. Otherwise every neighbor has at least
two colors available. Any two colors then cover the neighborhood
between them, so at most one color is light. Retain only that color,
or any single choice if all are heavy. Designate this vertex for the
majority argument. Lists already of size at most two are unchanged.
At most n edges were recorded.

The resulting lists have size at most two, and remain infeasible. By
the majority argument only two designated vertices are needed together
with the undesignated subsystem. Take a binary witness on this
restriction. Any assignment respecting that witness and the recorded
edges must use a discarded heavy color at one of those two vertices,
or it would color the restricted system.

For each such branch keep the star of the assigned vertex and remove
the assigned color from all its neighbors. The new system remains
infeasible, and the drop in M is at least δ/2. The induction parameter
therefore decreases by one. A certificate for it, together with the
star, excludes this branch. With at most six branches, the edge count
is bounded by n + 8n + 6(32ᵈ⁻¹ n + n), which is at most 32ᵈ n.

For initially full lists M = 3n. Every undirected edge of an
edge-critical graph has at least one orientation in the resulting
certificate. Otherwise deleting that edge would leave the certificate
intact. Comparing with the degree sum gives δ ≤ 2 · 32ᵈ. Taking
d > 6/c finishes the argument.
