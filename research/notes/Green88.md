# Green 88 and power savings in the cube

A subset of the $N$ by $N$ by $N$ grid is *pairwise two-comparable* if each pair of distinct points is strictly ordered in the same direction in at least two coordinates. We prove that there is an absolute $d<2$ for which every such set has at most $N^d$ points.

The proof follows [Mira Leung’s qualitative density estimate and rectangular induction](https://github.com/miraleung/formal-conjectures-proofs/tree/main/green-88). This formalization uses three line labels on every triangle vertex, averages over common residue triples, and estimates long lines simultaneously. No priority claim is made.

## Coarse boxes

Fix a sufficiently large constant $m$. Divide each side of an $A$ by $B$ by $C$ box into at most $m$ blocks of equal length, padding the last one if necessary. For each occupied box and each axis, record the fraction of that axis block used by points in the box.

Each original coordinate value occurs in at most $2m$ occupied boxes. Indeed, fixing the value forces the other two coordinates to increase together. Their block indices therefore trace a chain in the $m$ by $m$ grid. Summing the recorded fractions over all boxes costs at most $2m^2$ per axis.

Call a box heavy if all three fractions exceed or equal a small fixed threshold $1/E$. There are at most $2Em^2$ such boxes. A line of heavy boxes fixes two of the three block indices. We handle long lines first, leaving a family with at most $J$ boxes per line for a fixed large $J$.

## The remaining heavy boxes are sparse

Choose one residue per axis modulo the block length on that axis. Mark a remaining box if each of its projections contains the corresponding residue. The three witnesses may be different points. Any box is selected with probability at least $E^{-3}$.

Two marked boxes sharing a block index have witnesses with exactly the same original coordinate. A strict increase in one other block index therefore forces a weak increase in the third. This implies a triangle removal bound for the marked family.

On each line, give the boxes distinct labels between 1 and $J$. Each box receives a triple of labels, one for each line through it. Make a tripartite triangle with the three block indices as vertices and attach the *entire* label triple to each vertex. Two vertices then determine their box uniquely. Any further triangle would have the same labels throughout and three distinct witnesses of the form
$$
(x',y,z), \qquad (x,y',z), \qquad (x,y,z').
$$
If all the primed coordinates differ from the originals, the three weak order conditions contradict one another. Thus the graph consists of edge-disjoint triangles with no accidental triangles. Mathlib’s triangle removal lemma bounds their number by $o(m^2)$ for fixed $J$. Averaging over the residues gives the same bound on the remaining heavy boxes.

## Closing the induction

We prove a bound of $m(ABC)^r$ with $7/12 \le r<2/3$ and $m^{2-3r}\le2$. Normalize the induction cost of a full sub-box to one.

* A light box with projection fractions $x,y,z$ costs at most $(xyz)^r \le E^{-1/12}(x+y+z)$ after compressing its projections.
* All $t\ge J$ heavy boxes on a long line have total cost at most $t^r\le t J^{-1/3}$ by applying induction once to their union. Each box occurs on at most three such lines, so overlaps are harmless.
* Each of the few remaining heavy boxes costs at most one.

Choosing $E=1000^{12}$, $J=(1000E)^3$, then $m$ sufficiently large and $r$ sufficiently close to $2/3$ makes the sum at most $m^2/16$. This absorbs the rounding of the block lengths and proves the induction. On a cube, take lexicographic powers of the original set to remove the factor $m$, leaving exponent $d=3r<2$.
