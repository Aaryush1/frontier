# Independent finite sums with an arbitrary fixed clique bound

For any fixed r and k, all sufficiently large n have the following
property. In every graph on [1,n] with no clique of size r, there are
positive integers a₁,…,aₖ for which all nonempty subset sums lie in
[1,n] and form an independent set. Each aᵢ exceeds the sum of all
previous aⱼ. In particular these sums give exactly 2ᵏ−1 vertices.

The Frontier target asks for r = 3 and strictly increasing terms. The
stronger assertions are formalized as `strengthened895`, `rapidInj895`
and `cardFS895`. The threshold is nonconstructive. No assertion about
an infinite sequence is needed here.

## Attribution

An earlier formal proof for triangle-free graphs was reported in
[open-math-agents PR 3096](https://github.com/lefttosolve2/open-math-agents/pull/3096)
and a shorter proof in [PR 13004](https://github.com/lefttosolve2/open-math-agents/pull/13004).
Our argument and Lean implementation were developed independently.
After deriving the argument we learned from the first PR description
that it also used an idempotent ultrafilter, a finite analysis of pairs
and compactness. We make no priority claim.

## Pair distributions

Fix a free additive idempotent ultrafilter p on the natural numbers.
It exists by compactness of the subsemigroup of free ultrafilters and
the idempotent theorem. A sum of ultrafilters means an ordered sample,
first from the left summand, then from the right, adding their values.
The choice in the second sample may depend on the first. This order
matters even though the underlying addition is commutative.

Call a distribution on pairs realizable if some ultrafilter on r-tuples
has that distribution at every projection to positions i,j with i < j.
Realizable distributions are closed under addition by adding the two
r-tuples in order. For any graph with no r-clique, the edges have
measure zero under each such distribution. Otherwise the finitely many
conditions that all these pairs are edges hold simultaneously for some
r-tuple, which would give a clique. This argument even works with
oriented relations forbidding a complete forward pattern.

We use three idempotent letters, the distributions of

    A = (x,0),     B = (0,x),     C = (x,x)      with x sampled from p.

C is realizable by using the same sample in every row. All six two-letter
words with distinct letters are realizable. Take r successive samples
and regard them as independent in the ordered ultrafilter sense.

* Giving row i exactly sample i realizes AB.
* Giving row i the sum of samples from i through the end realizes AC.
* Giving row i the sum from the beginning through i realizes CB.
* Reversing row order gives the three coordinate swaps.

Here a nonempty run of any letter is that single letter by idempotence.

Every word involving both coordinates is realizable. The first
two-coordinate step is either C or a distinct two-letter block.
Suppose q has been realized and ends in s. Then q+s=q. To append
another letter t, use q+t=q+(s+t) and realize the block s+t. If
s=t there is nothing to change.

## Applying the pattern lemma

Sample the k terms in increasing order from p. At each step the term
may be required to exceed the sum of all previous ones, since p is
free. The resulting ultrafilter on k-tuples has the property that any
pair of nonempty subset sums has a distribution represented by a word
involving both coordinates. A term contributes A, B, C or zero
according to its membership in the two subsets. Thus this pair avoids
the graph. Intersect over the finitely many pairs to obtain the
desired superincreasing k-tuple for any graph on the natural numbers.
At the last index where two subsets differ, that term outweighs all
earlier ones, giving distinct sums.

If the finite theorem failed, take a sequence of larger and larger
counterexamples and a free ultrafilter limit of their adjacency
relations. In each finite interval send all out-of-range indices to a
fixed vertex. The pullback cannot admit a complete forward pattern of
length r, and the same is true in the limit by finite intersection.
Apply the infinite-domain result, giving finitely many positive sums.
In some sufficiently large counterexample they all lie in the interval
and all the required nonadjacencies hold, a contradiction.
