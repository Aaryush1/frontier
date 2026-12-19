# An odd-market disproof by double counting

A complete strict profile on $2m+1$ agents always admits an $m$-stable matching for $m\ge3$. Therefore the universal threshold cannot eventually be $\lceil N/2\rceil$. The [Lean checker record](../checks/7b6147.json) covers that disproof.

The odd-market result and the matching exchanges are prior work. See [Y. Chen’s preprint](https://doi.org/10.5281/zenodo.24593321), [s66lem’s combinatorial proof](https://github.com/s66lem/conjectures/blob/main/results/fanelli-moscardelli/PROOF.md) and [the earlier formalization](https://github.com/lefttosolve2/open-math-agents/pull/1883). Our independent Lean implementation counts pairs outside two-step neighbourhoods. This lets us avoid classifying the connected components of the mutual preference graph.

## The graph

Ranks start at 1. Being single has rank $2m+1$. Two agents block if each would improve by at least $m$ ranks. Write $G$ for the graph of pairs ranking one another among their first $m$ choices. Let $x(v)$ be the agent ranked $m+1$ by $v$. A matched agent can improve by $m$ ranks only toward a top-$m$ choice. A single agent can also improve toward $x(v)$.

Assume there is no stable matching at this threshold. Take any maximal matching of $G$. It leaves a nonempty odd set of uncovered vertices. Leave any one of them, $s$, single and pair the others arbitrarily. The only possible blocking pair is $s,x(s)$, so $x(s)$ must also be uncovered and rank $s$ in the top $m$. The same applies to $x(x(s))$, which is distinct from $s$. Pairing $x(s)$ with $x(x(s))$ forces $x(s)$ to rank $s$ first. Consequently $x$ permutes the uncovered set with no cycles of length one or two.

In fact every uncovered vertex $s$ is isolated. Otherwise, replace a matched edge $ab$ by $sa$ and extend to a maximal matching. Both the predecessor of $s$ and its predecessor under $x$ must now become covered. The only new partner available is $b$, a contradiction.

Let $J$ consist of the nonisolated vertices. There are at least three isolates, so $|J|\le2m-2$. Every maximal matching of $G$ covers exactly $J$. For an edge $vs$, any maximal matching containing it acts on the vertices by a graph automorphism. Otherwise we could replace two of its edges by a single edge leaving nonadjacent nonisolates exposed. In particular, neighbours have equal degrees and every simple three-edge path closes to a cycle. The number $c_v$ of vertices within distance two of $v\in J$ is therefore at most $2\deg(v)$, since they lie in the union of the neighbourhoods of $v$ and $s$.

## Counting

For each $v\in J$, let $s(v)$ be its worst neighbour in $G$ and $d_v$ the rank of that neighbour. Write $v\to w$ when $w$ is outside the two-step neighbourhood of $v$ and has rank strictly less than $d_v+m$ at $v$. This includes arcs to isolates. A reciprocal pair of arcs must have an endpoint $v$ with the following property.

* The other endpoint $w$ is $x(s(v))$, and $w$ would block with the single $s(v)$ if matched to $v$.

For an arc to an isolate this property holds at the source. To see both assertions, take a maximal matching containing $v s(v)$ and, in the reciprocal case, $w s(w)$. Pair $v$ with $w$ and leave $s(v)$ single. Pair $s(w)$, if present, with an isolate distinct from $x(s(v))$. Protect the extra choice of the single if it is among the remaining isolates, by pairing it with its first or $(m+1)$st choice. The distance restriction prevents cross-edges. The only other possible objection to the stated property is that $x(s(v))=s(w)$ and $s(w)$ ranks $s(v)$ in its top $m$. Interchanging $v,w$ then forces the property at $w$, as the reverse obstruction would require an incompatible rank.

Write $a_v$ for the number of outgoing arcs. For every $v\in J$,

$$
2a_v \ge 2(m+d_v-c_v) \ge |J|-c_v+2 .
$$

For the first inequality at most $c_v-1$ of the first $m+d_v-1$ choices lie nearby. The second uses $c_v\le 2\deg(v)\le 2d_v$. Summing counts all ordered distant pairs inside $J$ plus at least $2|J|$. Conversely each unordered distant pair contributes at most one arc, with one extra if reciprocal. Each extra arc and each arc to an isolate uses the property above at some vertex, at most once per vertex because $x(s(v))$ is unique. This gives the reverse inequality.

Hence equality holds throughout. Every vertex of $J$ has $d_v=\deg(v)$, so all its first $d_v$ choices are its graph neighbours. Each distant pair in $J$ has an orientation. Each $v$ uses its unique extra choice.

## Equality is impossible

Suppose $v$ uses its extra choice on $w$ and $s=s(v)$ has degree at least two. Then $s\to w$, and $w$ likes $s$ in its top $m$. The required property cannot hold at $s$ since $w$ would be too well matched. If $w$ is nonisolated, the arc is reciprocal and the property cannot hold at $w$ either. It would force $s$ to rank $s(w)$ first because $w$ is ranked $m+1$ at $s$. The first choice is a graph neighbour, contrary to the distance restriction.

Thus every nonisolated vertex has degree one. Partners rank one another first. Arcs now go to top-$m$ choices, so no reciprocal pair is possible. Each vertex $v\in J$ uses its extra choice on one isolate, called its colour. Partners have different colours by the blocking property.

For an arc $v\to w$ within $J$, write $s,t$ for the partners of $v,w$. Pair $v$ with $w$ and $t$ with its colour. Leave $s$ single. The only possible obstruction forces $v,t$ to have the same colour. Apply the same reasoning to the orientation between $v,t$ to force equal colours on one of the original edges. This is impossible. Hence the top $m$ choices of any $v\in J$ can consist only of its partner and its colour, contradicting $m\ge3$. Finally, if all agents are isolated, matching $x(s)$ to its second choice already prevents its objection to the single $s$. This completes the proof.
