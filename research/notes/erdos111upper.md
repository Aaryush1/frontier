# Erdős 111, upper variant

For every ε > 0 there is an ℵ₁-chromatic graph G satisfying h_G(n) ≤ 2 n^(1+ε) for every n ≥ 1. The graph depends on ε. The lower-bound question about every ℵ₁-chromatic graph is separate.

This formalization follows the outline by [@chris01-dev with Claude Code](https://github.com/chris01-dev/erdos-111-conjecture) in [Open Math Agents PR 10424](https://github.com/lefttosolve2/open-math-agents/pull/10424), which credits [@JaviSoto, PR 2927](https://github.com/lefttosolve2/open-math-agents/pull/2927) for cardinal levels and the top coloring. See also Tanner Clary's [PALOMAR-2026-11-27-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000058). We wrote a fresh Lean proof with recursive line digraphs and two short inductive invariants.

## Finite samples

Let L(D) have the directed edges of D as its vertices. Consecutive edges (x,y) and (y,z) form an arc. Define T₀(X) to be the complete loopless digraph on X and Tₖ₊₁(X) to be L(Tₖ(P(X))), where P denotes the power set.

On any finite sample S of at most s^(k+1) vertices of Tₖ(X), one can give each vertex a bit c and a bit d so that c(y) = d(x) along every arc x → y, while each sample vertex has at most s sample predecessors of the same c-color. In the base case take both bits constant. At the next step call an underlying vertex heavy if more than s arcs of the sample enter it. There are at most s^(k+1) such vertices for a sample of size at most s^(k+2). Apply induction to them to obtain c and d.

Set F(x) equal to c(x) at heavy vertices and to 1 − d(x) otherwise. Give each arc (x,y) the pair F(x), F(y). If x is light, the total number of entering sample arcs is at most s. If x is heavy, any matching predecessor (u,x) must have u heavy too, since a light u gives F(u) = 1 − c(x). The matching arcs therefore inject into the same-colored heavy predecessors of x.

Deleting monochromatic edges in the underlying undirected graph now costs at most n s. This also works for any subgraph obtained by discarding some links.

## Chromatic number

Tₖ(P(X)) cannot have a proper X-coloring. A proper coloring on a line digraph induces a coloring of its base by the sets of colors leaving each vertex. Descending k levels would contradict Cantor's theorem.

For nonempty X, Tₖ(X) projects to X with a countable tag so that equally tagged neighbors have distinct projections. In the inductive step, project each arc to a point distinguishing the two projected subsets of X of its endpoints. Tag it with both endpoint tags and the membership bit of this point in the first projected subset. Consecutive equally tagged arcs cannot choose the same point, as the membership bits in the middle set would conflict.

Take X to have levels α < ω₁ of size ℶ_(α+1). Project D = Tₖ(P(X)) to P(X), and label each arc by the level of a point distinguishing the projections of its endpoints whenever these differ. Keep only links between differently labelled vertices of L(D). The labels give an ℵ₁-coloring. Suppose a countable coloring exists. For each vertex of D, record one outgoing arc label per color if available. When x → y have the same record, the arc's label must be in the record, since y has an outgoing arc of the same color and consecutive such arcs must have equal labels.

Refine the record by the vertex's tag and the restriction of its projected subset to the levels in the record. Countably many levels are bounded below ω₁, so all data fit into X. This would properly X-color D, a contradiction.

Finally choose k > 1/ε and s = ⌈n^ε⌉. The finite estimate applies since n ≤ s^(k+2), and n s ≤ 2 n^(1+ε).
