# A counterexample to Written on the Wall II conjecture 72

This graph has 25 vertices in five layers. Join every pair in adjacent
layers, and make the two outer layers cliques. The three vertices in the
middle layer are pairwise nonadjacent. No other edges are present.

```mermaid
flowchart LR
    A["10 vertices, clique"] --- B(("L"))
    B --- C(("x"))
    B --- D(("y"))
    B --- E(("z"))
    C --- F(("R"))
    D --- F
    E --- F
    F --- G["10 vertices, clique"]
```

The outer vertices have eccentricity at least four. The two gates $L,R$
have eccentricity at least three, and the three middle vertices have
eccentricity at least two. These bounds follow by counting layers crossed
on a walk to a far endpoint. The average is at least $92/25$. The left
gate has four independent neighbors, namely $x,y,z$ and any left endpoint.
Consequently the conjectured lower bound is at least

$$
\left\lceil\frac{92}{25}+\frac43\right\rceil
=\left\lceil\frac{376}{75}\right\rceil=6.
$$

An induced tree with at least three vertices can use at most one vertex
from each outer clique. Any two would be adjacent and have exactly the
same neighbors outside the pair, so a connected larger tree would contain
a triangle. If the tree uses two middle vertices, it cannot include both
gates because the four vertices would form a cycle. Removing a gate cuts
off its entire outer clique. The tree then has at most the three middle
vertices, the other gate and one endpoint. If the tree uses at most one
middle vertex, it again has order at most five. A path using one vertex
from each layer attains five.

The Lean disproof works in every universe and uses only the lower
bounds and the induced-tree upper bound. Earlier counterexamples include
[J. J. Gebendorfer’s family](https://github.com/google-deepmind/formal-conjectures/issues/7662)
and [C. Rolando’s 17-vertex example](https://doi.org/10.5281/zenodo.24662163).
No minimum-order claim is made.
