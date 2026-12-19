# Parallelograms of all areas in one color

**Erdős 189, parallelogram variant.** In every finite coloring of the
real plane, some one color contains the four vertices of a parallelogram
of every prescribed positive area. The pinned Frontier statement has a
negation in front of this assertion, so the required contribution is a
disproof of that statement.

## Attribution

This result was previously proved by avivorly with Codex
(gpt-6.2-astra), as reported in
[open-math-agents PR 37124](https://github.com/lefttosolve2/open-math-agents/pull/37124)
and [Palomar entry 000140](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000140).
The [newer catalogue](https://github.com/google-deepmind/formal-conjectures/pull/8928)
has the positive statement. We used the mathematical outline in
[open-math-agents issue 123353](https://github.com/lefttosolve2/open-math-agents/issues/123353)
and the public descriptions of the original PR and
[PR 123215](https://github.com/lefttosolve2/open-math-agents/pull/123215)
to guide this work. These point to symmetric pairs, affine-invariant
averages, shears, Gram estimates and a pigeonhole argument.
We reconstructed the details and wrote the Lean proof from scratch
without reading the earlier Lean proofs. We make no priority claim.

## The average

Use a positive normalized linear mean \(M\) on bounded real functions
on the real line, invariant under all invertible affine substitutions.
No measurability hypothesis is required. All iterated averages below
are in the written order, from outermost on the left to innermost on
the right. We never exchange them.

Here is one construction. In an abelian group, start with evaluation at
zero. For a finite list of translations, successively average each
translation over its first \(n+1\) powers. On a function taking values
in \([0,1]\) the resulting average changes by at most \(1/(n+1)\) under
each listed translation. This follows by telescoping along the
corresponding coordinate. Take an ultrafilter limit as the finite list
grows and n tends to infinity. This gives an invariant mean. Use it
once on the additive real line and then average its dilations using
another such mean on the group of nonzero reals. This yields M. The
Lean implementation extends some linear maps algebraically to all
functions and uses order estimates only on bounded functions.

## A color with many symmetric pairs

For \(t\ne0\), write
\[
  u(t,x)=(x/t,1/t).
\]
Let \(B_i(t,x,p)\) indicate that the points \(p\pm u(t,x)\) both have
color i. Set this indicator to zero at \(t=0\). Write \(P_p\) for the
iterated mean of the two center coordinates. We claim that some i has
\[
  m=M_t M_x P_p B_i(t,x,p)>0.
\]

If there are n colors, two of the \(n+1\) points
\(p+2j u(t,x)\), \(0\le j\le n\), have the same color. For indices
j and k the center of the pair is \(p+(j+k)u(t,x)\) and a half-diagonal
is \(u(t/(k-j),x)\). Thus the sum of the finitely many translated and
rescaled pair indicators dominates one for every nonzero t. Averaging
first over the center removes the translations, and averaging last
over t removes the dilations. A singleton has mean zero by translation
invariance. The claim follows.

## Shears and a Gram estimate

Fix this color and omit its subscript from B. Let \(2a\) be any
positive target area. Suppose the color contains no such parallelogram.
We then have
\[
  B(s,x,p) B(t,x+ats,p)=0.
\]
Indeed the determinant of the two half-diagonals is \(-a\), so the
four endpoints in alternating order give a parallelogram of area
\(2a\). The Lean proof also checks the catalogue's orientation and
parallel-line conditions.

Use the average \(E=M_s M_v M_x P_p\) and the functions
\[
 F_t=B(t,x+tv,p),\qquad H_t=B(t,x+ats,p),\qquad G=B(s,x,p).
\]
Write \([U,V]=M_t M_r E(U_t V_r)\), treating G as a constant family
when used in this expression. For bounded functions this gives a
bilinear form with
\[
 [U,U]\ge (M_t E U_t)^2.
\]
To prove this, first average the square of a sum of N samples over
N successive independent copies of M. Diagonal terms are at most
\(N\sup |U|^2\). Each of the \(N(N-1)\) ordered off-diagonal terms
gives \([U,U]\), by averaging in the fixed order and using the symmetry
of the pointwise product. Hence \([U,U]\ge0\) by letting N grow.
Apply this to \(U_t-M_t E U_t\) to get the bound. In Lean the sampling
step is an induction on N with an arbitrary initial partial sum.

Let \(X=[F,F]\), so \(X\ge m^2>0\). The basic calculation is
\[
 [F,H]=[H,F]=[H,H]=[F,G]=[G,F]=X,\qquad
 [H,G]=[G,H]=0.
\]
For two distinct slopes b and c, translations of x followed by an
invertible affine substitution in v give
\[
 M_v M_x P_p f(x+bv+h,p)g(x+cv+k,p)
  = M_d M_x P_p f(x,p)g(x+d,p).
\]
Use this formula on \(F_t F_r\) with slopes t and r, and on the two
mixed products with one slope zero. For \(H_t H_r\) use it in s with
slopes at and ar. For \(F_tG\) use v with slopes t and zero, then
average over s to obtain the same value X. Each exceptional equality
of slopes involves a singleton in the relevant parameter. The other
equalities follow because G is a constant family and \(H_tG=0\)
pointwise. No symmetry of the general iterated form is assumed.

Finally take \(V_t=F_t-G+k(F_t-H_t)\). Expanding gives
\[
 0\le [V,V]=[G,G]-(1+2k)X.
\]
This fails for large k. The contradiction proves that every positive
area occurs in the chosen color.
