# A necessary condition on the two colors in Erdős 197

Can the natural numbers be partitioned into two sets, each permitting an
enumeration with no increasing or decreasing arithmetic progression of
length three as a subsequence?

**Partial result.** Suppose such a partition exists. Fix an arithmetic
progression $a+d j$, with $d>0$, and a natural number M. For all
sufficiently large u, **both** colors must occur among its terms with
$u\le j\le 2u-M$.

This does not settle Erdős 197. The argument was developed independently,
with no priority claim. The complete Lean proof of the necessary condition
appears in `Erdos197.lean`. The direct Lean check and axiom report are in
`test.log`. This is a partial result without a Frontier verdict.

## Ranks

Assign the first color the even ranks, in order of its enumeration, and
the second color the odd ranks in its order. This gives a coloring c and
an injective function r to the natural numbers. For any monochromatic
progression $x<y<z$ of length three,
$$
 r(y)<\min(r(x),r(z))\quad\text{or}\quad
 r(y)>\max(r(x),r(z)).
$$
Call this the turning condition. It is preserved on any fixed arithmetic
progression by restricting c and r to the indices of that progression.

In fact, existence of such c and r is equivalent to the original question.
Neither color can contain a whole tail. Otherwise take a point of least
rank in the tail and then a point of least rank strictly to its right.
Reflecting the first through the second violates the turning condition.
So both colors are infinite, and enumerating each by increasing rank works.

## Rigidity inside a monochromatic interval

First note that comparisons between consecutive points on any equally
spaced lattice alternate directions, by the turning condition.

Consider a progression of three points in the interval, with step an odd
number d of lattice units. Then the first comparison has the same
direction as the comparison from its first point to the next lattice
point. Likewise the second comparison has the direction of one lattice
step starting from its middle point.

To see the first assertion, induct on d. The case d = 1 is immediate.
For d at least 3, take the inner progression obtained by moving each
endpoint inwards by two units and leaving the center fixed. The inner
progression has step d − 2. Its first comparison has the desired
direction by induction and alternation. If the outer progression had the
other direction, both outer endpoints would dominate their respective
inner neighbors in rank, or both would be dominated by those neighbors.
On the lattice of step two between the original endpoints, there are d
comparisons. The first and last have the same direction by alternation
because d is odd. This rules out both possibilities. The second assertion
follows from the first by alternation at steps one and d.

## Four simultaneous comparisons

Let $d=4k+2$. Suppose the whole interval from x to $x+2d+3$ is
monochromatic. The four inequalities
$$
 r(x+2d-1+i)<r(x+i),\qquad i=0,1,2,3
$$
cannot hold simultaneously.

Indeed, let $y=x+d+i$. If $r(y)<r(y+1)$, rigidity with odd step
$d-1$ gives $r(y)<r(y+d-1)$. The displayed inequality then gives
$r(y)<r(y-d)$. The turning condition forces $r(y)<r(y+d)$.
Use rigidity again on the lattice of step two, since $d/2$ is odd.
This gives $r(y)<r(y+2)$.

By alternation we can choose i equal to 0 or 1 so that the premise holds
both at y and at $y+2$. Hence
$r(y)<r(y+2)<r(y+4)$, a contradiction.

## From a finite obstruction to an eventual one

Suppose arbitrarily late intervals $[u,2u-M]$ are entirely of a single
fixed color. Select an earlier one with first point $a\ge M+10$, so
its first eleven points all have that color. Choose a later one starting
at u so large that $u\ge a+11$ and every point at least u has rank
higher than all the earlier eleven. This is possible by injectivity.

Set $k=\lfloor(u-a-3)/8\rfloor$ and $d=4k+2$. For each i from 0
through 3, the three points
$$
 u-(2d-1)+i,\qquad u+i,\qquad u+(2d-1)+i
$$
are monochromatic. The first lies among the eleven earlier points.
Its rank precedes the middle rank, so the last rank must also precede
the middle rank. These are exactly the four forbidden comparisons above
with $x=u$. The needed interval ends at $u+2d+3\le 2u-M$.

This proves the eventual claim for each color, including on any fixed
arithmetic progression.
