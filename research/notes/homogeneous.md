# A compact monolithic space without a countably generated neighborhood filter

This is a counterexample to the statement in the Frontier catalog for
Arhangel’skii’s Problem 17. The chain construction was inspired by the
[public solution by shakayami with Claude Opus 5.5](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Homogeneous.monolithicSpace_exists_nhds_generated_countable.lean).
The Lean formalization uses a direct description of coordinate traces.

For each subset A of the first uncountable ordinal, keep a record
(β, A ∩ [0,β]) at each β ∈ A. Regard these records as the coordinates
set to true in a Boolean product. The points of the space are exactly
those satisfying the following consistency condition. Whenever (β,S)
is present, the records at heights α ≤ β are precisely (α, S ∩ [0,α])
for α ∈ S with α ≤ β. Taking α = β forces β ∈ S and S ⊆ [0,β].
The occupied heights recover A. Each pairwise constraint is closed,
so the resulting subspace is compact and Hausdorff.

A countable collection of neighborhoods at a point can each be shrunk
to a basic cylinder. The coordinates in all these cylinders together
mention only countably many heights. Toggle membership at a height
above all of them. The new point still belongs to every neighborhood
in the collection. Since Hausdorff spaces separate points, this rules
out a countable local base everywhere.

To control the weight of every subspace, fix a dense subset D of it.
For a given coordinate i, let T consist of the points of D at which i
is present. If T is nonempty, choose x in T. If some record of x is
missing from a point of T, take a record of least such height and a
point y in T missing it. All records common to x and y are strictly
below that height, since any later common record would force that
missing record. By minimality, these common records occur in every
point of T. If no record is missing use y = x. In either case the
points of D containing every record common to x and y are precisely
T, since i is itself a common record.

There are at most |D|² + 1 traces. The coordinate functions are
continuous into a Hausdorff space, so their restrictions to D already
determine them on the subspace. Finite intersections of the coordinate
fibers yield the required weight bound at every infinite cardinal,
which proves monolithicity.
