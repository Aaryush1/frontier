# Erdős 1199, an ultrafilter criterion and recurrence obstructions

The standalone file `Combined1199.lean` uses only the pinned import.
The [Lean output](all.log) records axiom dependencies. For the informal argument for the automatic case, see [Automatic.md](Automatic.md).

Run this command from the root of a Frontier checkout at commit `d804db3611549231fc27028f56ed708970a92204` with this research directory present and the Lean dependencies installed.

```sh
cd lean
lake build 'FormalConjectures.ErdosProblems.«1199»'
lake env lean ../research/calculations/erdos1199/Combined1199.lean
```

This is a conditional development. There is no Frontier verdict for the
full problem. The proof was developed independently with no priority
claim.

## The criterion

Let c be a two-coloring of the natural numbers. A monochromatic sumset
A+A with A infinite exists if and only if there is a free ultrafilter p
and a color i such that

* c(n+n) = i for p-almost every n.
* For p-almost every n, c(n+m) = i for p-almost every m.

The forward implication follows by taking any free ultrafilter
containing A. For the converse, build an increasing sequence. The next
term must belong to the two large sets above, be larger than all earlier
terms, and give sums of color i with each earlier term. This is a finite
intersection of large sets.

Thus in a hypothetical counterexample, for each free p, the two colors
must disagree. Applying this to the image of p under n ↦ 2dn + a + dk
gives, for g(n) = c(2(a+dn)), d positive, and each k,

\[
  g(n+m+k)\ne g(2n+k)
\]

for p-almost every n and then p-almost every m.

## Recurrent progressions suffice

Suppose that every finite prefix of one such g occurs again arbitrarily
far out. Take a free ultrafilter p on the offsets such that g(n+k) = g(k)
for p-almost every n, for each fixed k. Write p+p for the iterated sum
ultrafilter. It too returns g to itself, since two successive returns
preserve every fixed coordinate.

The preceding disagreement law forces g(2n+k) to be the opposite of g(k)
for p-almost every n. Applying this conclusion twice gives
g(2(n+m)+k) = g(k) for p-almost every n and then p-almost every m.
Applying the same conclusion to the return ultrafilter p+p gives the
opposite inequality, a contradiction.

It is enough for the sequence of equality indicators between consecutive
terms of g to be recurrent. This gives returns of every initial word up
to a global swap of the two colors. If a return flips the colors, take
a longer return covering that first offset and the word. If the second
also flips, adding the offsets gives an exact return.

## Finite-word obstructions

Let g(n) = c(2n). Fix a word length L+1 and a lower bound r for an
offset. There is K such that for all n ≥ K the complement of the word
of length L+1 starting at 2n occurs at n+i for some r ≤ i ≤ K.

Otherwise, for each t choose a bad index n(t) ≥ t, with no such offset
up to t. On a free ultrafilter of t the words at 2n(t) are equal to
one fixed word. Use the disagreement law for the image ultrafilter of
n(t) at all L+1 positions simultaneously. This gives t and then a
sufficiently large u such that r ≤ n(t) ≤ u and the word at n(t)+n(u)
complements the word at 2n(u). That contradicts the choice of n(u).

Taking successively larger lower bounds on the offsets gives any fixed
number of pairwise disjoint copies inside a bounded window. In
particular, a sufficiently long run beginning just to the right of n
forces the opposite color at any fixed offset from 2n.
