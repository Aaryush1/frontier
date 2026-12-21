# A reduction for the half threshold in Frankl's conjecture

The two Lean files prove an equivalence. The conjecture itself remains open.

* `MonotoneLift.lean` constructs a uniform counterexample on a larger ground type from a positive inclusion-monotone weighted counterexample.
* `Equivalent.lean` handles zero weights and proves `FranklPosterior.frankl_iff_increasing`. On one side is the universal assertion with the pinned rational half threshold. On the other side, members of any finite union-closed family can carry arbitrary nonnegative real weights increasing under inclusion. Some point must occur in at least half the total weight. Neither direction assumes finiteness of the ambient type.

The equivalence ranges over **all** families and ground types. The construction changes the family. It gives no implication for lower constants without additional work, since the auxiliary points can have frequencies arbitrarily close to one half.

## Proof

Suppose all coordinate weights are strictly less than half the total. Discard rows of zero weight. The support remains union closed by monotonicity and contains a nonempty row. Divide each remaining weight by the smallest positive weight to get weights w ≥ 1 with equality somewhere.

For N copies of this finite support, give a tuple x the product weight W(x). Let d(x) be the integer satisfying

    2^d(x) ≤ W(x) < 2^(d(x)+1).

The rounded weight D(x) = 2^d(x) lies between W(x)/2 and W(x). Despite this factor of two, every coordinate in every copy still has strict minority weight when N is sufficiently large. Here is the quantitative argument used in Lean.

Let M be the total weight and b the largest coordinate weight. Only finitely many coordinates appear, so b exists. Set q = 1 + (M−2b)/(b+1). Then q > 1 and (q+1)b < M. For a fixed point i, put f(s) = log q if i belongs to s and f(s) = −log q otherwise. Then

    Σ_s w(s) exp(f(s)) ≤ bq + (M−b)/q = r < M.

Choose a positive integer N with 2r^N < M^N. Suppose some copy has at least half the D-weight containing i. Permuting copies preserves D, so the same is true in every copy. Thus Σ_x D(x) Σ_j f(x_j) ≥ 0. Using exp(t) ≥ 1+t and then factoring the product sum gives

    M^N ≤ 2 Σ_x D(x)
        ≤ 2 Σ_x D(x) exp(Σ_j f(x_j))
        ≤ 2 Σ_x W(x) exp(Σ_j f(x_j))
        ≤ 2r^N.

This contradiction rules out all such coordinates.

Encode a tuple as a disjoint union of N tagged copies of its rows. Append any subset of the common initial segment {0,…,d(x)−1} of fresh labels. The tuple now contributes exactly D(x) distinct rows. The block dimensions are monotone under coordinatewise inclusion. Taking a union of two tagged rows takes the coordinatewise union of their tuples, and their labels still fit the new initial segment. Hence the enlarged family is union closed.

Each fresh label occurs in at most half of each block, by the injection that erases the label. There is a block of dimension zero from repeating a row of weight one. Every fresh label is absent in this block, giving strict minority overall. Combined with the bound on the tagged old coordinates, this proves the reduction. Constant weights give the reverse implication.

## Reproduction and scope

Run [replay.py](replay.py) as described in the [reproduction instructions](README.md#reproduction). [The recorded checks](checked.txt) use the three standard Lean axioms. No Frontier verdict has been obtained for the unrestricted conjecture.

This reduction was developed by OpenAI GPT-6 as a research subagent. The task was motivated by the monotone-distribution question in Luke Ivers' [0.4002 formalization](https://github.com/lukeivers/frankl-union-closed-4002-lean4), which adapts Yang and Zhang's entropy method. No code or certificate from that repository is used here. The Lean argument uses the pinned Formal Conjectures definitions and Mathlib. No priority claim is made.
