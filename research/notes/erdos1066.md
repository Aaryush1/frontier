# A family of Euclidean contact graphs for Erdős 1066

## Statement and provenance

The pinned higher-dimensional question asks for one c > 0 such that every
n-point configuration of minimum distance at least one in dimension d ≥ 1
has a subset of size at least cn/d with all pairwise distances strictly
greater than one. We prove the negation. For each k ≥ 0 set
q = 2^(2k+1). Then

$$
  g_{3q}(4q^2) \leq 2 + \sqrt{2q}.
$$

This addresses the uniform higher-dimensional bound. The planar limit
question remains outside its scope.

The pinned Formal Conjectures commit 7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc
marks the question open. The newer catalogue cites an earlier
[Lean disproof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000001&version=1).
[PR 3754](https://github.com/lefttosolve2/open-math-agents/pull/3754)
credits cjchaffin using Codex gpt-6.2-astra. In reconstructing the
geometry we used the mathematical description of the Kerdock construction,
extra group coordinates and squared-norm bound in
[sturdy4days’ PR 174479](https://github.com/lefttosolve2/open-math-agents/pull/174479).
[Cameron-Lyons’ PR 122003](https://github.com/lefttosolve2/open-math-agents/pull/122003)
also described polar forms and trace quadratics. We used these PR descriptions
only. The Lean code was written from scratch. We include the antipodes of
all the vectors, doubling the point count in the described construction.
We make no priority claim.

## Alternating forms

Let F be the field with q elements. Its trace R to the two-element field
satisfies R(1) = 1 since the extension has odd degree. Also R(x²) = R(x)
by invariance under Frobenius. On the additive group V = F × 𝔽₂ set

$$
 B_a((x,t),(y,u))=R(a^2xy)+(R(ax)+t)R(ay)+uR(ax),\quad a\in F.
$$

These are symmetric biadditive forms with zero diagonal. If a ≠ b, the
sum of the two forms is nondegenerate. To see this, suppose (x,t) is in
its radical. Test with (0,1) to get R(ax) = R(bx) = r. Put c = a+b ≠ 0.
Testing with (y,0) gives

$$
 R(c^2xy)+(r+t)R(cy)=0\qquad\text{for all }y.
$$

If r+t = 0 this forces x = 0, since a nonzero coefficient of y could be
inverted and tested against R(1). Thus also t = 0. If r+t = 1 it forces
c²x = c and cx = 1, contradicting R(cx) = r+r = 0.

Choose a quadratic refinement Qₐ of each form. This means that

$$
 Q_a(v+w)=Q_a(v)+Q_a(w)+B_a(v,w).
$$

A refinement on a subgroup extends across a new coset z by setting
Qₐ(v+z) = Qₐ(v)+Bₐ(v,z). The four cases of adding old and new elements
follow from biadditivity, symmetry and vanishing diagonal. A maximal
partial refinement therefore covers V.

## Inner products and distances

For group a ∈ F and label s = (b,c) ∈ V take the vector whose V-coordinates are

$$
  (-1)^{Q_a(x,t)+R(bx)+ct}.
$$

Distinct vectors in one group have dot product zero because a nonzero
linear character changes sign under a translation. Across two different
groups the dot product has magnitude √(2q). Indeed, if f is the sum of
the two exponents then the square of that dot product is

$$
 \sum_{d\in V}\sum_{v\in V} (-1)^{f(v+d)+f(v)}.
$$

Only d = 0 contributes. For each d ≠ 0 the linear part of the exponent is
the sum of the two forms evaluated against d. Nondegeneracy gives a
translation reversing all signs.

Set r = √(2q). Append q coordinates, putting √r in coordinate a and
zero in the others. Now every squared norm is 2q+r and every distinct
dot product is r or −r. Include the negative of every vector. These
4q² vectors have the same squared norm, and opposite points on a line
have dot product −2q−r. After scaling by 1/√(4q) the minimum distance
is at least one. Dots of r before scaling give distance exactly one.

If h vectors yield pairwise distances strictly above one, before scaling
their off-diagonal dots were at most −r. Consequently

$$
 0\leq \left\|\sum_i v_i\right\|^2 \leq h(2q+r)-h(h-1)r,
$$

which gives h ≤ 2+√(2q). Since n/d = 4q/3 grows faster than this upper
bound, a positive uniform constant cannot exist.
