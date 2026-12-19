# Eight colours suffice for a counterexample to Green 53

For every nonnegative integer $d$ there is a partition of some binary vector space into **eight colour classes** such that $A+A$ contains no affine subspace of codimension at most $d$ for any class $A$. As in the pinned statement, classes may be empty. We make no claim about the smallest possible number of colours.

The construction adapts [@bdilouya’s 258-colour counterexample](https://github.com/lefttosolve2/open-math-agents/pull/297587). See also [the related work on Katznelson’s question over the integers](https://hexagonmath.org/2612.01885v1) submitted by Ryan Alweiss. The improvements here use five scores with a longer path test and a single class for all large negative deviations of their sum.

## Six outer classes

Use $M$ blocks, each consisting of a leading bit and a suffix of $q$ bits. Independently for each of five scores, each block, and each possible suffix, assign a random bit. Define
$$
v_j(x) = 2\,\#\{\text{blocks where the assigned bit agrees with the leading bit}\}-M.
$$
Use any matching class among the five rules $v_j(x)>d$ and the sixth rule $\sum_j v_j(x)<-5d$. Every remaining point satisfies $|v_j(x)|\le9d$ for all $j$.

For each of the six outer classes, its sumset misses the vector with a 1 on every leading bit and zero suffixes, even if up to $d$ blocks are edited. Such a difference forces $|v_j(x)+v_j(y)|\le2d$, ruling out two points in the same class. The edits can satisfy any consistent system of at most $d$ binary linear equations. Indeed, the block contributions to the required correction have a basis of size at most $d$.

## Two central classes

Let $B=2^k$ with $k$ sufficiently large in terms of $d$. Take
$$
M=32B^8,\qquad q=640k,\qquad N=M(q+1),\qquad T=B^9,\qquad h=64M.
$$
Choose $T$ random $N$-bit steps. They can simultaneously meet every affine subspace of codimension at most $d$ and satisfy the following separation property. For every word of $h$ step labels, at least $2B^8$ blocks distinguish in their suffixes all distinct formal prefix parity vectors of that word.

To show this, a fixed nonempty fibre of a linear map to $d$ bits contains at least a $2^{-d}$ fraction of the space. A union bound over all maps and starting points bounds the probability of a missed fibre by $1/4$. For a fixed word, the probability that a block fails to separate is at most $h^2/2^q$. A union bound over words and subsets of $30B^8$ bad blocks gives at most
$$
T^h\,2^M (h^2/2^q)^{30B^8}\le 1/4.
$$

Fix such a step table. A word with $h$ distinct formal prefix vectors and a fixed starting point cannot stay in the central region unless all five scores at all $h$ visits lie in $[-9d,9d]$. On $2B^8$ separating blocks, every visit uses fresh signs for each score. Counting by toggling those bits and bounding the central binomial coefficient gives an upper bound on the probability of any such path,
$$
2^N T^h \left(\frac{18d+1}{B^4}\right)^{5h}<1.
$$
The main exponents in base $B$ are at most $(641+576+32)M$ in the numerator and $1280M$ in the denominator. This is where five scores suffice.

The graph of central points joined by the chosen steps is therefore bipartite. An odd cycle of minimal length would have distinct vertices until its final step. If it had at least $h$ edges, its first $h$ visits would give a forbidden path. A shorter odd cycle would have different formal prefix parities at its identical endpoints, contradicting separation after padding the word. The Lean proof constructs the colouring directly by lifting to formal parity vectors. Each connected component there maps injectively into the original space, so one may colour by the parity of the displacement to a common representative. The two colour classes of this graph both have sumsets missing every step. Together with the six outer classes they give the stated partition.
