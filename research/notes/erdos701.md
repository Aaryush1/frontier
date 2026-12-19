# Chvátal’s star bound by a sign reflection

Let D be a lower family of subsets of a finite nonempty set X and let A be an intersecting subfamily. We show that |A| cannot exceed the largest star in D.

The mathematics follows Fan Chang, Hong Liu and Miao Liu, [*A proof of Chvátal's conjecture via a sharp correlation inequality*](https://arxiv.org/abs/2609.19123). Their stronger correlation theorem gives the desired result. This fresh formalization uses its reflection idea directly on D, with a fixed coordinate to complete the sign function and a direct count of pairs by their symmetric difference. The earlier [boonsuan/chvatal formalization](https://github.com/boonsuan/chvatal), registered as PALOMAR-2026-09-17-000004, and [Open Math Agents PR 5767](https://github.com/lefttosolve2/open-math-agents/pull/5767) provide prior Lean proofs.

## The matrix

For each subset z ⊆ X take q(z) = 1 if z contains a member of A, and q(z) = −1 if the complement of z contains a member of A. These prescriptions are consistent by intersection. At all remaining positions take the sign according to membership of a single fixed coordinate, making q antipodal.

Write χₓ(z) = (−1)^|x ∩ z| and K(x) for the uniform average of q(z) χₓ(z) over z. Orthogonality gives ∑ₓ K(x)² = 1. Antipodality gives K(∅) = 0 and K(x) = 0 when x has even size.

Use the real symmetric matrix T indexed by D with T(x,y) = K(x △ y).

## Upper bound

For fixed nonempty s choose i ∈ s. In every pair (x,y) with x △ y = s exactly one endpoint contains i. The pair is determined by that endpoint and a bit specifying which endpoint it was. Thus there are at most twice the size of an i-star many pairs. Weighting each such pair by K(s)² and summing gives

    trace(T²) ≤ 2 maxᵢ |{x ∈ D : i ∈ x}|.

## Lower bound

For a ∈ A let vₐ be the indicator of the subsets of a. Since D is lower, all those subsets belong to D. The Walsh sum of vₐ at z vanishes whenever a meets z, by pairing subsets that differ in one coordinate of the intersection. At every remaining frequency q(z) = −1. Expanding the matrix-vector product thus gives T vₐ = −vₐ.

The matrix has zero entries between sets of the same parity. Multiplying vₐ(x) by (−1)^|x| therefore gives another eigenvector, now for eigenvalue +1. The first family is independent by evaluating a dependence at an inclusion-maximal term with nonzero coefficient. Twisting by parity preserves independence, and the two eigenspaces are disjoint.

Consequently the eigenvalue 1 of T² has multiplicity at least 2|A|. Its other eigenvalues are nonnegative, so trace(T²) ≥ 2|A|. Combining the two estimates proves the star bound.
