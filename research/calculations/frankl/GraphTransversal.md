# A local transversal criterion for Frankl's conjecture

`GraphTransversal.lean` imports `GraphLinear`. The main theorem is
`FranklTransversal.transversal_half`. Let G be a subfamily of A generating
A under unions. Suppose that

* Every generator has at most D points, with D ≥ 2.
* At each active point p, any set of other points meeting every generator
  containing p has at least h elements.
* (D−1) h ≥ 2^(D−1) − 1.

Then the half-frequency conclusion holds. For example, the thresholds
h for D = 3, 4, 5, 6 are 2, 3, 4, 7 respectively. Any h generators
containing p and pairwise disjoint away from p suffice for the second
condition at p. The theorem does not impose any upper bound on point
multiplicity. It does not resolve the unrestricted conjecture.

## Proof

For each point p compare unavailable inputs s and locks t. An input s is
unavailable if s lacks p and s ∪ {p} is absent from A. A lock at t means
p belongs to t but t ∖ {p} is absent from A. All other rows come in
pairs differing only at p. If p is strictly rare, there are more
unavailable inputs than locks at p.

For each unavailable input s at p, take all inclusion-minimal extensions
t of s in A containing p. Each adds a point besides p. Choose one such
additional point from each extension. These chosen points hit every
generator x containing p because s ∪ x contains some minimal extension.
Thus each unavailable input has at least h outputs.

Fix an output t. Write B(p) for the union of t ∖ s over all inputs s at
p giving this output. If q belongs to B(p), every row contained in t
containing p must also contain q. Otherwise union with the corresponding
input would give a proper intermediate extension. In particular

* B(p) is contained in any generator inside t containing p, so its
  size is at most D.
* Every q in B(p) except possibly p is locked at t.
* Any two nonempty B(p) are equal or disjoint.

For the last fact, a common q means a witnessing input at p missing q
also misses the other index r. Thus r belongs to B(p), and likewise p
belongs to B(r). Inside t the points p and r now imply each other,
so their inputs at t coincide.

Group pairs (p,s) by their common nonempty block B = B(p). Its size b
satisfies 2 ≤ b ≤ D. Fix any index r of the group. Every input in the
group misses every index of the group. The map

    (p,s) ↦ (t ∖ s) ∖ {r,p}

injects this group into the subsets of B ∖ {r}. Indeed, among the
indices different from r only p can be absent from the code. Restoring
r and p recovers t ∖ s and hence s.

If r is locked, all b points are locked and the group has at most
2^(b−1) pairs. Otherwise r is the only possible index and the empty
code cannot occur since each minimal extension adds another point.
The group then has at most 2^(b−1) − 1 pairs and b−1 locks. In either
case the number of pairs per lock is at most (2^(D−1)−1)/(D−1).
This uses the monotonicity of (2^k−1)/k for positive k.

Distinct blocks are disjoint, so summing over all outputs contradicts
the strictly greater number of unavailable inputs when the threshold
holds.

## Reproduction

Build `FranklGraph`, `GraphLinear`, `GraphTransversal` in order in the
pinned Lean environment with the olean directory on `LEAN_PATH`. Use
the same strict flags as the other graph modules. The source ends with
an axiom audit. This is a separate development by OpenAI GPT-6 using
Lean, Mathlib and Frontier's definitions, without a claim of priority.
