# A tree obstruction to Erdős 597

The construction is due to Howe, Huffman, Kohlmeyer and Kruer (2026).
See [Erdős 597](https://www.erdosproblems.com/597) and an
[earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos597.erdos_597.lean).
The formalization here proves a uniform negative partition relation.

Let $\kappa$ be any infinite cardinal and $\alpha$ its initial ordinal.
Take the tree of finite sequences in $\alpha$, with edges adjoining a
single entry. It has $\kappa$ vertices. Length parity makes it bipartite.
It contains no infinite complete bipartite graph since any vertex has
at most one parent. Indeed given two distinct vertices on one side,
some vertex on the other side is a child of both, which is impossible.

Identify $\alpha^2$ with pairs $(i,j)$ in lexicographic order.
For $(i,j)<(u,v)$ color the edge blue exactly when
$$i<u<j\quad\text{and}\quad v<j.$$
All remaining edges are red.

* In a red clique, every predecessor $(i,j)$ of $(u,v)$ satisfies
  $i\le u$ and $j\le\max(u,v)$. The predecessors fit inside a bounded
  square and hence number fewer than $\kappa$. The red order type is
  at most $\alpha$.
* In any blue copy of the tree choose a vertex whose first coordinate
  is minimal. All its children must have strictly larger first coordinates,
  so both their coordinates are smaller than the parent's second
  coordinate. Again a bounded square cannot hold $\kappa$ children.

The Lean theorem `negative_relation` works for every target red order
type strictly larger than $\alpha$. Singular cardinals also work since
the product of two cardinals less than an infinite cardinal remains
less than it. Specializing to $\kappa=\aleph_1$ gives the requested
disproof. The tree is infinite and the finite variant remains separate.
