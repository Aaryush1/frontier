# A monochromatic infinite sumset in every two-coloring

The checked statement includes repeated summands. It suffices to work
with natural numbers. One may remove zero from the resulting infinite
set without losing any required equalities.

## Provenance and scope

The strategy is due to Huang, Lian, Shao, Xiao, Xu and Zhang,
[arXiv 2607.17333](https://arxiv.org/abs/2607.17333). We learned its
structure from the public mathematical comments accompanying
[the earlier formalization by HongJin HE](https://github.com/hongjin-he/erdos-lean)
as adapted in [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1199.erdos_1199.lean).
The imported problem comes from Frontier’s pinned Formal Conjectures.
The Lean code was written afresh without consulting the earlier proof
code. A short argument for thick color classes comes from our previous
partial work on word reflection.

## The opposition law

Use the compact semigroup of ultrafilters on the naturals. An
ultrafilter is free when it contains every tail. Write p + q for the
sum formed by sampling n from p and then m from q, taking n + m.

For a coloring c, a monochromatic sumset exists exactly when some free
p has the same color on c(2n) for p-almost every n and on c(n+m) for
p-almost every n and then p-almost every m. One direction takes a free
ultrafilter concentrating on the given infinite set. In the other,
select successively larger terms from finitely many large sets. Each
new term must have the right double color, allow almost every future
term, and give the right sums with all previous terms.

Assume the conclusion fails, and put g(n) = c(2n). Apply the criterion
to the image of p under n ↦ 2dn + a. For every d > 0 and a ≥ 0,

    g(a + d(n+m)) ≠ g(a + 2dn)

for p-almost every n and then p-almost every m. Two colors turn every
such inequality into an exact complement relation.

## Long constant runs are impossible

For each fixed L and r there is a K such that, whenever n ≥ K, the word
of g on [2n,2n+L] occurs complemented at n+t for some t in [r,K].
Otherwise choose bad indices n(k) ≥ k for the bounds k. Along a free
ultrafilter of k the word at 2n(k) is fixed. Apply the opposition law to
the image ultrafilter and all L+1 offsets. Pick k with n(k) ≥ r and
then j ≥ n(k), with both words equal and with the opposite word at
n(k)+n(j). This contradicts badness at n(j).

Taking L = 1 and r = 0 gives a uniform K. A constant run of color i
on [a,a+S], with a ≥ K and S ≥ 2K+2, forces the opposite run throughout
[2a,2a+S]. Indeed, for position 2a+j use the reflection at a+⌊j/2⌋
and offset j mod 2. The reflected sample lies in the original run.

Now fix S = 2K+2 and reflect the newly forced run back with r = 1.
A sufficiently late i-run of length S+1 therefore produces another
such run a positive, uniformly bounded distance ahead. Iteration gives
bounded gaps in positions of color i. Arbitrarily long late i-runs
would also force arbitrarily long opposite runs, a contradiction.

## Making a coding with long constant runs

Let X be the space of all binary arrays with coordinates (d,a) for
positive speeds d and nonnegative offsets a. A shift by n advances the
offset by dn. Denote the ultrafilter limit action by p·x. For the base
point x(d,a) = g(a), let J swap colors and let D double speeds. The
opposition law says

    (p+p)·x = J D (p·x)

for every free p. The map J commutes with D and all shifts.

Choose a minimal compact left ideal L in the free ultrafilters and an
idempotent e in L. Set M = L·x. The idempotent gives y = e·x = JDy.
If M met JM, then Jy would belong to M by minimality. Write Jy = u·x
for u in L. Since u+e = u, also u·y = Jy. Consequently

    (u+u)·x = u·(Jy) = y.

Yet the opposition law gives (u+u)·x = JD(Jy) = Jy, impossible.

The disjoint compact sets M and JM admit a continuous binary
observation G which vanishes on M and swaps values under J. The proof
works in any compact Hausdorff totally disconnected space with a free
continuous involution. Cover the space by finitely many clopen patches
disjoint from their images. Starting with a patch containing M, give
each pair of patches priority on orbits still unassigned.

Consider the coloring h(n) = G(n·x). For y = p·x in M all shifts of y
lie in M. Continuity and a finite intersection in p give arbitrarily
long late zero runs of h. The preceding run argument yields a
monochromatic sumset for h and a free q witnessing equal off-diagonal
and double colors. Those colors are precisely G((q+q)·x) and
G(D(q·x)). They must differ by the opposition law, a contradiction.
