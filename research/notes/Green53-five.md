# Five colours suffice for a counterexample to Green 53

For every $d$ there is a partition of a finite binary vector space into five classes such that no class $A$ has $A+A$ containing an affine subspace of codimension at most $d$. As in the formal statement, classes may be empty. We make no claim about the minimum number of colours.

The proof develops [@bdilouya’s 258-colour construction](https://github.com/lefttosolve2/open-math-agents/pull/297587). See also the [related work on the integer Katznelson problem](https://hexagonmath.org/2612.01885v1) submitted by Ryan Alweiss. Our previous [eight-colour proof](Green53.md) used five scores, six outer classes and two central classes. Sampling local data from a shared pool reduces the number of scores from five to three. The old outer rule then gives six classes in total. Allowing distinct shifts for the outer classes saves one more colour.

## Shared suffixes and three outer classes

Take
$$
u=2^d(67(d+1)+2),\qquad B=2^k,\qquad M=4B^8,\qquad N=64uM,\qquad q=144k
$$
where $k$ is sufficiently large in terms of $d$. A point consists of $M$ triples of leading bits and $N$ data bits. For each block, sample $q$ data coordinates with replacement to obtain a suffix. We ensure that each data coordinate is read by at most $4q$ blocks. For each of three scores, and independently for every block and suffix, assign a random bit. The score counts blocks where this bit agrees with the corresponding leading bit.

Write $X,Y,Z$ for the scores and $e=4dq$. Use the first applicable rule.

1. If $Y>Z+e$, assign colour zero.
2. If $Z>X+e$, assign colour one.
3. If some score $H$ has $|2H-M|>10e$, assign colour two.
4. Split the remaining central region into two colours as described below.

For colour $j$ among the first three, consider the shift that flips every leading bit except bit $j$ and changes no data bit. The shift can be corrected to meet any consistent system of at most $d$ binary linear equations by editing at most $d$ input coordinates. Indeed, the contributions of the input coordinates span the required correction, so a basis of at most $d$ suffices. Each edit affects at most $4q$ blocks. The resulting shift complements two scores and preserves one, each up to an error of $e$.

For colours zero and one the shift complements the two scores being compared. This precludes two points of that colour. For colour two we have $Y\le Z+e$ and $Z\le X+e$. The primed scores of the other point satisfy these same inequalities, with $X+X'$ and $Y+Y'$ within $e$ of $M$, and $|Z-Z'|\le e$. Hence $|2Z-M|\le4e$ and $|2X-M|, |2Y-M|\le10e$. This contradicts the test for colour two.

## Two central classes

Choose $T=u^2M$ independent uniform steps in the $(3M+N)$-dimensional space. They can simultaneously meet every affine subspace of codimension at most $d$ and ensure every nonempty subset of at most $2M$ steps has sum with at least $N/4$ nonzero data bits. Indeed, a fixed nonempty fibre of a linear map to $d$ bits contains at least a $2^{-d}$ fraction of the space. The union bound over maps and points gives probability at most $1/4$ of missing any such fibre.

A fixed nonempty sum has independent uniform data bits. The expected value of $2$ raised to its number of zeros is $(3/2)^N$. The number of subsets of at most $2M$ step labels is at most $u^{2M}(1+1/u)^T$, by weighting each subset of size $j$ by $u^{2M-j}$. Thus the chance of a subset violating the weight condition is at most
$$
u^{2M}(1+1/u)^T3^N / 2^{7N/4}\le1/4.
$$

Fix these steps. For a word of $M$ labels, record the formal prefix parity vectors immediately before the successive steps. Two different prefix vectors yield data strings differing in at least $N/4$ positions. Consequently, for one block, the probability its suffix fails to distinguish them is at most $(3/4)^q$. The probability of any word having at least $M/2$ bad blocks is bounded by
$$
T^M 2^M (M^2(3/4)^q)^{M/2}\le 1/4.
$$
The expected value of $2$ raised to the number of times a given data coordinate is sampled is $(1+1/N)^{Mq}\le4^q$. So the probability any data coordinate is sampled more than $4q$ times is at most $N/4^q\le1/4$.

Fix the samples. Whenever a word has distinct formal prefix parities, each of the three scores sees fresh random bits at every visit on at least $M/2=2B^8$ blocks. For a given starting point and such a word, the central binomial bound gives probability at most
$$
\left(\frac{20e+1}{B^4}\right)^{3M}
$$
of staying in the central box for all $M$ visits. There are $2^{3M+N}T^M$ choices of point and word. Since $N=O_d(M)$, $T=O_d(B^8)$ and $e=O_d(k)$, their product with this probability is less than one for sufficiently large $k$. This is the gain from sharing data across blocks.

The graph on central points joined by the chosen steps is bipartite. A shortest odd cycle of length at least $M$ would have distinct formal prefix parities through its first $M$ vertices, which is excluded by the preceding calculation. A shorter odd cycle would give a nonempty subset of at most $M$ labels with sum zero, contradicting the weight condition. The Lean proof colours the graph by lifting to the formal parity space. Each connected component there maps injectively into the original space, so the parity of displacement from a common representative gives a two-colouring. Both central colours therefore miss all steps, which completes the construction.
