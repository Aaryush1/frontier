# Infinite cliques in high-chromatic subgraphs of Land’s construction

This is a proof of the equal-cardinal variant of [Erdős 1175](https://www.erdosproblems.com/1175) using Johan Land's tree graph.
See the [Open Math Agents proof](https://github.com/lefttosolve2/open-math-agents/pull/304368)
for the earlier Lean treatment of triangles. We prove a general statement about
the same graph here without claiming priority. The question of forcing a
triangle-free subgraph by allowing the original graph to have arbitrarily
large chromatic number is separate.

Let $B$ be any infinite alphabet, $|B|=\kappa$. There is a graph of chromatic
cardinality $\kappa^+$ in which **every** subgraph of chromatic cardinality
greater than $\kappa$ contains a countably infinite clique.

Take all injective sequences in $B$ of ordinal length less than the initial
ordinal of $\kappa^+$. Join two sequences whenever one is a proper initial
segment of the other. Length is a proper coloring by $\kappa^+$ colors.
A proper coloring by $B$ would allow us to write down an injection from
$\kappa^+$ into $B$ by appending the color of the sequence constructed so
far at every step. Each color would be new by properness and the resulting
sequence would be injective, a contradiction.

Now fix an arbitrary subgraph $H$, whose edges need not be induced.
Call a set small if its vertices can be colored with $B$ in $H$. For
$x\in S$, the upper neighborhood $U_S(x)$ consists of those $H$-neighbors
in $S$ extending $x$.

Suppose every $U_S(x)$ is small and fix colorings $c_x$ on these neighborhoods.
For $y\in S$ choose an adjacent proper initial segment $p(y)\in S$ if possible.
If there is none, give $y$ a reserved color. Otherwise assign the pair
$$\big(y(\operatorname{length}(p(y))),\ c_{p(y)}(y)\big).$$
There are only $\kappa$ colors. For adjacent $y,z$ with $y$ shorter, the
longer sequence has a lower neighbor. If both get pairs with equal first
entries, the two selected positions in $z$ agree by injectivity. Hence the
same proper initial segment was chosen. The second entries must then differ
because the local coloring of that segment's upper neighborhood is proper.

Consequently every set that is not small has some upper neighborhood
that is not small. Starting from all vertices of $H$ and iterating inside
these neighborhoods yields a sequence whose terms are pairwise adjacent.
The Lean theorem `land_infinite_clique` records this sequence explicitly.
