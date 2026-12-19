# A parity construction of dense 5-critical graphs

For each integer t ≥ 1 there is a 5-critical graph on 8t+8 vertices
with minimum degree at least t+1, so c = 1/8 works.

The public theorem names and section headings associated with
[open-math-agents #66159](https://github.com/lefttosolve2/open-math-agents/pull/66159)
by Jakeybakeypants suggested using odd cycles, an intermediate set of vertices
and spike colorings. That result uses 12t+6 vertices. We worked from those
hints without reading the earlier adjacency definitions or proof bodies.
We make no claim of priority.

## The graph

Use four anchors A,B,C,D with edges AB and CD. Take two disjoint cycles
X and Y of common odd size m=2t+1, indexed from 0 through 2t. Join C
to each vertex of X and D to each vertex of Y. Add 2m middle vertices
W indexed by (false,x) and (true,y). Join A and B to every W.
Define the remaining edges by the following neighborhoods.

* The vertex (false,x) is adjacent to x on X and every vertex of Y
  of parity opposite to x.
* The vertex (true,y) is adjacent to y on Y and every vertex of X
  of the same parity as y.

Each pair (x,y) has a unique common middle neighbor. The two cycle
neighborhoods of every middle vertex are nonempty, and at least one
contains t vertices. Each cycle vertex has at least t middle neighbors
in addition to its anchor. Every anchor has at least t neighbors
in addition to its partner. This gives the claimed degree bound.

## Obstruction to four colors

The colors on A and B differ. Order the other two colors as α,β with
α different from the color on C and β different from the color on D.
Such an order exists because C and D have different colors. X uses
every color other than that of C by oddness. Y uses every color other
than that of D. Take x colored α and y colored β. Their common middle
neighbor sees all four colors, a contradiction.

## Four colors after any edge deletion

In the basic coloring take A=0, B=1, C=3 and D=2. Put a single spike
of color 2 on x in X and a single spike of color 3 on y in Y. Alternate
colors 0 and 1 on each remaining path. Among the middle vertices,
only the unique common neighbor w of x and y sees both 2 and 3.

For any deleted incidence between a cycle and a middle vertex w,
choose its endpoints as w and one spike. Choose the other spike among
the neighbors of w on the other cycle. Give w the color of the first
spike. Each other middle vertex has an available color in {2,3}.

For a deleted A-w edge arrange both cycle neighborhoods of w to avoid
color 0. On its singleton side put the spike at the unique neighbor.
On the other side put the spike at the minimum index of its parity
class, 0 or 1. Every remaining neighbor on that side occurs later with
the same parity, so choose the phase of the alternating path to give
all of them color 1. Give w color 0. Swap the anchor colors for B-w.
For a deleted AB edge, give both anchors color 1 and use the same
coloring of w.

For a deleted CD edge take C=D=3 and both spikes color 2. Give all
middle vertices color 3. For a deleted C-x edge use x as a spike of
color 3 and give the Y spike color 3 as well. All middle vertices can
take color 2. Exchange the roles for a deleted D-y edge. For a deleted
cycle edge alternate 0,1 along the opened cycle, leaving its former
spike color free for all middle vertices.

Thus deleting any edge permits four colors. Giving one endpoint a
fresh color gives five colors on the whole graph. Deleting any vertex
also permits four colors by restricting a coloring after deleting an
incident edge.
