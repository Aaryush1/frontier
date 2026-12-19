# A matching proof of Written on the Wall II, conjecture 84

[Jonas J. Gebendorfer](https://github.com/google-deepmind/formal-conjectures/issues/7663)
proved that a finite connected graph with a cut vertex contains an induced tree
of order at least twice its radius. The issue records an earlier
[Lean proof by Yixing Zhang](https://github.com/ProblemHunter/wowii84-lean/tree/722b098bafb5371c1e7c7f23b3f7f9d8a7fb22aa).
See also the Open Math Agents attempts
[#3709](https://github.com/lefttosolve2/open-math-agents/pull/3709),
[#7876](https://github.com/lefttosolve2/open-math-agents/pull/7876) and
[#8577](https://github.com/lefttosolve2/open-math-agents/pull/8577).
The argument below uses Gebendorfer's stronger theorem as its goal and
follows his deletion strategy. It replaces the structural analysis of
the remaining graph by a matching and an explicit induced comb.

## Deletions

Fix a positive integer $r$. In a smallest counterexample to the bound
$2r$ for graphs of radius at least $r$ with a cut vertex, a geodesic already
gives at least $r+1$ vertices. Therefore $r\ge2$.
If deleting a non-cut vertex $z$ leaves a cut vertex, the smaller graph
must have a vertex $x$ whose distances to the other remaining vertices
are all less than $r$. These distances do not increase when $z$ is restored.
A geodesic from $x$ of length at least $r$ must reach $z$ at step $r$.
Hence $z$ is the unique farthest vertex from $x$, at distance $r$.
Call every vertex of eccentricity $r$ a center.

In fact this conclusion holds for **every** non-cut vertex.
If a deletion of $q$ failed to preserve a cut, choose any original cut $c$.
A side opposite $q$ would still be separated from the rest after deletion,
unless $q$ itself formed a singleton side at $c$. Hence $q$ is a leaf
attached to $c$. Any other cut apart from $c$ would still separate one side
from $c$ after deleting $q$, so there is no such cut. Take vertices $z,b$
at distances $r-1,r$ along a geodesic starting at $c$. They are different
from $q$ and from each other. Every vertex other than $q,c$ can now be
deleted preserving $c$, since one of $z,b$ remains. Assign a center to each
such deletion as above. These $|V|-2$ centers must be distinct, yet none
can be $q,b,z$. Indeed $q$ and $b$ are at distance $r+1$, and $z$ is at
distance $r$ from $q$. This contradiction proves the assertion.

## Matching and convexity

At each vertex $x$ choose an arm ending at a non-cut vertex $f(x)$.
For non-cut $x$ use $x$ itself. For a cut vertex choose a side avoiding
a vertex at distance at least $r$ from $x$. Such a side avoids all centers.
Choose a farthest vertex of the side from $x$. It cannot be a cut vertex,
since there would be a vertex even farther on the opposite side of that cut.
For every center $a$,
$$d(a,f(x))=d(a,x)+d(x,f(x)).$$

This identity in both directions shows that distinct centers have distinct
ends. Conversely, the unique-farthest observation injects the non-cut
vertices into the centers. Finiteness now implies that every end is the
end of an arm based at a center.

In particular if $y$ lies on a geodesic between centers $a,b$, choose a
center $c$ with $f(c)=f(y)$. The distance identity gives
$d(t,y)=d(t,c)+d(c,y)$ for both $t=a,b$. Adding forces $c=y$, by the
triangle inequality. Thus all such geodesics consist of centers.

## Uniform arms and the comb

For a center $x$ put $h_x=d(x,f(x))$. Choose a center $a$ whose unique
farthest vertex is $f(x)$. For an adjacent center $y$ we have
$$d(a,y)+h_y<r=d(a,x)+h_x\le d(a,y)+1+h_x.$$
Switching $x,y$ shows their heights agree. Convexity makes the height $h$
the same at all centers. It is positive since some cut vertex has a
nontrivial arm whose end is matched to a center.

Choose a center $a$ and a center $b$ whose unique farthest vertex is
$f(a)$. Then $s=d(a,b)=r-h$ is positive. Otherwise every center must
equal $a$ by the distance identity, yet choosing a vertex outside the
arm side at $a$ gives a different end and hence a second center.

Take a shortest $a,b$ path and adjoin to every path vertex a shortest
path to its arm end. The arm sides exclude all other centers. Distances
between distinct arms are the sum of the distances from the two bases
and the distance between those bases. Thus there are no overlaps or
extra edges. This induced tree has
$$(s+1)(h+1)=2r+(s-1)(h-1)\ge2r$$
vertices, a contradiction.

Finally, for minimum degree at least two a geodesic already proves
conjecture 84. For minimum degree one the neighbor of a leaf is a cut
vertex unless the graph is a single edge, where the result is immediate.
