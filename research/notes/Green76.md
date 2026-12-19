# Green 76 and weak rectangle nets

Let $A$ be a finite planar set and $k$ a positive integer. There is a finite planar set $P$ with
$$
k |P| \le 480 |A|
$$
that meets every closed axis-parallel rectangle containing at least $k$ points of $A$. The hitting points may lie outside $A$. Taking $k=1000$ answers the pinned Green 76 question. Taking $k=960$ supplies the threshold for its existence variant. These are two consequences of the same weak-net proof.

## Proof outline

First shrink each rich rectangle to the bounding box of the points it contains. These boxes form a finite family, so only its inclusion-minimal members need to be hit. The proof works with indexed lists of points, allowing repetitions.

**Packing.** For an indexed family of boxes with no strict containments, maximum depth $D$ and matching number $v$, we bound the number of boxes by $2^{26}Dv$. The geometric argument labels boxes using the crossing order and processes scales in decreasing powers of 16. Each box stops at one scale with one orientation. A box stops when it witnesses local crowding, accumulates enough charges from larger scales, or reaches scale one. A shrinking window on the label differences lets each round reuse the previous bound for all but the most recent scale. Double counting controls how many boxes can stop by accumulating charges. The resulting assignment spreads one unit of weight per box over discrete intervals. Their weighted counts of intersecting pairs yield the packing bound.

**Integer covers.** Double weights on grid points inside a box whose weight is too small. Each step raises total weight slowly. The packing bound forces some grid point to belong to many of the selected boxes, so its weight must instead grow quickly. This gives a list of $n$ points meeting each box at least $k$ times with $n/k \le 2^{27}v$, for some positive $k$.

**Rounding.** Starting with any list of $n$ points meeting each box at least $k$ times, a sample of at most $240n/k$ points leaves a family of matching number at most $n/(2^{28}k)$. To see this, duplicate the list eight times. A large disjoint family missed by a sample would have many certificates made by choosing four points per box, one near each extreme. Each certificate excludes many indices from the sample. The number of possible certificates is bounded by encoding their chosen indices and one of three symbols per index. Counting sample-certificate pairs in both orders gives the sample bound. An integer cover of the remaining family now has at most half the original cost $n/k$. Iteration costs at most $480n/k$ points.

## Prior work

The geometric argument builds on [Shira Zerbib’s linear piercing theorem](https://hexagonmath.org/2612.01301v2). The certificate method follows ideas of [W. Rao, T. Eom and M. Kim](https://arxiv.org/abs/2610.16703). Earlier Open Math Agents contributions by @yizhizhangxiu, [#266922](https://github.com/lefttosolve2/open-math-agents/pull/266922) and [#267013](https://github.com/lefttosolve2/open-math-agents/pull/267013), report the stronger constant 80. The present formalization independently implements a single stopping scale per box with shrinking charge windows. It makes no claim of priority or of an improved constant.
