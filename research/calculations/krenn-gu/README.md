# A discrete proof of the Krenn–Gu obstruction

Prior result and key ideas of alternating contractions, omission and the two-endpoint method from [rrajasek95](https://github.com/rrajasek95/krenn-conjecture/tree/56f495ae11cf4729e6173477cb25afff7342c8cf), FC #6627. See the [published mathematical outline](https://github.com/rrajasek95/krenn-conjecture/blob/56f495ae11cf4729e6173477cb25afff7342c8cf/proofs/krenn-gu-all-orders-two-replica-proof.md). The strategy below is a fresh reduction via one finite recurrence, used in this self-contained Lean implementation. It avoids formal power series, rotations, differentiation, polynomial invariant theory and polarization.

## Wick pairing

Let W(S,w;L) be the sum over perfect matchings on vertices in S with assigned colors w and a multiset L of auxiliary rows, corresponding to extra vertices. The rows have zero pairings with each other, each pairs with an original vertex by the supplied entry of the row. Ordinary vertices pair by their symmetric edge weight. Use a multiset for all these nodes. Each occurrence is labelled, even when two rows or colors agree. Expanding at any one occurrence is the fundamental matching recurrence. In particular W=0 if |L|>|S|.

For each vertex choose two distinct colors. K(L,R) is the sum over choices w of one of the colors at each vertex of W(S,w;L)W(S,w';R) times the product of local signs, w' the opposite choice. Swapping L,R multiplies by (-1)^|S|. The sole transfer rule is
~~~
sum_{l in L} K(L-l,R+l) = sum_{r in R} K(L+r,R-r).              (W)
~~~
To prove, first combine all vertices in two copies, with zero cross pairings. Sum over changing the copy index of any one node, weighted by +1 for the first copy, -1 for the second. This sum vanishes by induction on the matching recurrence, since the two changes of a single edge cancel. Antisymmetrize over all choices of w. For an original vertex the two nodes are now in the same copy, and opposite choices cancel. Only the auxiliary changes remain. Factoring back into two matching sums gives (W). This is the infinitesimal replica identity, proved combinatorially.

## Root vanishing

Fix a root p and remove it, leaving S. Rows are indexed by p's three colors, chosen from the target. For one row h, W(S,w;h) is 1 for the constant word h and zero otherwise by the source. For |L|>1 and w mixed missing color h, use the pairs (w_i,h) at all sites. For a single row i in K(L,i), only i=h contributes, by the one-row identity. Apply (W) to (L+h,0). All contributions from removing h are equal, with positive multiplicity. It follows that W(S,w;L)=0. In particular all binary mixed moments vanish.

Let P_a(L) be W at the pure word a. With the constant pair (a,b), K(L,R) is now exactly
P_a(L)P_b(R)-P_b(L)P_a(R), since |S| is odd. By (W) at (L+b,0),
~~~
(1+count_b L)P_a(L) = count_a L * P_b(L+b-a).
~~~
Thus P_a(L)≠0 implies a occurs in L, and P_c(T+c)≠0 for every c, with T=L-a.

Assume some nonzero pure moment at length >1. Choose a maximal length m, bounded by |S|. Choose a color a present in one T of length m-1 with nonzero P_a(T+a). Among these T maximize the multiplicity of a. Then P_b(T+a)=0 for b≠a, since stripping b would yield more a's. Similarly, if i≠a, both pure coefficients at T+a+a-i vanish. Apply (W) to (T+a+a, T-a+b). The right side vanishes by m maximal. On the left only removals of a survive. Each contributes P_a(T+a)P_b(T+b)≠0. This contradiction proves vanishing on every binary word and multiset of length >1.

## Omission and diagonalization

Delete q too, leaving U of even size. Fix distinct colors h,k. Let V be the q-row of color h, d_i the weight from p with color i to q with color h. For any multiset L of p rows, expand the original S moment with q colored h, remaining colors in {h,k}. On this palette
~~~
W_U(V+L) = [L={h}] pure_h - sum_{i in L} d_i W_U(L-i).
~~~
This includes the empty L as |S| is odd. Use (W) on (L+h, {V}) with |L|≥1, palette (h,k). Substituting the displayed identity on both sides cancels all d terms by symmetry and leaves (1+count_h L) P_k(L)=0. In particular all pure moments with two p rows vanish after omitting any q.

For each h, form matrices B_ih[p,r] (original pair with colors i,h) and C_h[r,q] (ordinary pure h moment on all except r,q), with zero diagonal. Expansion at p gives B_ih C_h = δ_ih I. On the diagonal this is the source, off the diagonal this is precisely the two-row vanishing above (expand C at p). Therefore C_h invertible and B_ih=0 for i≠h. Only within-color edges remain.

## Endpoint identity from a terminating recurrence

Fix p≠q, colors B,H. Use X,Y for B rows of p,q, U,V for their H rows, d,e for the respective pq weights. Let F(L) be the response tensor on vertices excluding p,q. All uses are restricted to B,H. K is the symmetric contraction there. If d≠0 we claim d times the pure B coefficient of F(0) is one. The root identities at p and q, expanded at the other endpoint, give
~~~
F(Y + iX + jU) = [i=1,j=0] pure_B - d i F((i-1)X+jU)
F(V + iX + jU) = [i=0,j=1] pure_H - e j F(iX+(j-1)U),
~~~
and symmetrically interchanging X,Y and U,V. In particular F(U+jY)=0=F(V+iX).

For arbitrary multisets L,M in X,Y define
~~~
C(L,M)=K(L+U,M+V)
T(L,M)=K(L,M+U+V)+e K(L,M).
~~~
Let D denote left minus right of (W) acting on L,M alone. Then
~~~
D T = C(L,M)+C(M,L),   D C = T(M,L)-T(L,M).
~~~
The sign in the second formula follows from the U move to the right and V move to the left. On the boundary L=iX, C(M,L)=0, and T(M,L)=0 for i≥1. Moreover
~~~
C(iX+Y,M) = -d i C((i-1)X,M),
T(iX+Y,M) = [i=1,M=0] - d i T((i-1)X,M).
~~~
Here the pure H coefficient of F(M+U+V)+e F(M) is 1 when M is empty by the second root identity. When M is nonempty it is 0, since X,Y have support only on B.

Set A(L,M)=d T(L,M)-[L=M=0]. Prove C=A=0. Otherwise choose largest |L|+|M| with a violation (bounded by twice the vertex count). At this total both C(iX,M) and A(iX,M) vanish for all i, by applying the boundary recurrences at total two larger. For reversed arguments C(M,iX)=A(M,iX)=0 as well. The case A(M,0) follows from (W) for C(0,M), because C(X,M-r)=0 by the forward boundary and C(Y,M-r)=0 by F(U+Y)=0. Now propagate all four zeros by induction on the count of Y in L, at fixed total. In D evaluated at (L-Y,M+Y), every left move has fewer left Y's, every right move of X likewise, while every right move of Y gives the desired term with the same nonzero multiplicity. The right hand sides contain only known lower-count values. Use the transposed equations too (D anticommutes with transposition). This contradicts a violation. Evaluating A(0,0)=0 gives the endpoint identity.

## Final obstruction

Expand each pure amplitude at p. The endpoint identity implies every nonzero edge contributes 1. Thus every color is a unique perfect matching. Two matchings cannot share an edge, and there cannot be a mixed perfect matching (its word would have a unique nonzero contribution). The Bogdanov lemma for three disjoint perfect matchings on more than four vertices gives a contradiction. See section 6 of the linked outline for the shortest-interior chord argument.

## Lean checks

The general complex statement passed the unmodified local Frontier checker for
Lean 4.33.1. See the [full self-contained file](../../attempts/monochromaticquantumgraph.eqsystem-no-solution-ge6-ge3/20261219-aaryush1-e033e6/solution.lean)
and [checker result](../../checks/e033e6.json). The proof uses only
`Classical.choice`, `Quot.sound`, and `propext`. The other graph statements
in this archive use this same theorem, specialized to concrete dimensions
or transferred from the reals to the complex numbers. The archive counts
different formal statements. These are consequences of the same result.

The files here are the intermediate Lean modules. The single-file version
linked above also includes the translation from the pinned list-based
definition of perfect matchings to the multiset computation.

Run these commands from the Frontier `lean` directory after setting `KG` to the absolute path of this folder.

```sh
export LEAN_PATH="$KG:${LEAN_PATH:-}"
lake env lean --root="$KG" -o "$KG/Core.olean" "$KG/Core.lean"
lake env lean --root="$KG" -o "$KG/Alternating.olean" "$KG/Alternating.lean"
lake env lean --root="$KG" -o "$KG/Network.olean" "$KG/Network.lean"
lake env lean --root="$KG" -o "$KG/Response.olean" "$KG/Response.lean"
lake env lean --root="$KG" -o "$KG/Vanish.olean" "$KG/Vanish.lean"
lake env lean --root="$KG" -o "$KG/Removal.olean" "$KG/Removal.lean"
lake env lean --root="$KG" -o "$KG/Diagonal.olean" "$KG/Diagonal.lean"
lake env lean --root="$KG" -o "$KG/Scalar.olean" "$KG/Scalar.lean"
lake env lean --root="$KG" -o "$KG/Coupled.olean" "$KG/Coupled.lean"
lake env lean --root="$KG" -o "$KG/Sides.olean" "$KG/Sides.lean"
lake env lean --root="$KG" -o "$KG/Endpoint.olean" "$KG/Endpoint.lean"
lake env lean --root="$KG" -o "$KG/Endgame.olean" "$KG/Endgame.lean"
lake env lean --root="$KG" -o "$KG/Obstruction.olean" "$KG/Obstruction.lean"
```
