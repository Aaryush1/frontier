# A second construction for Erdős 881

This construction gives a negative answer with k = 2002. The basis
contains zero and works for both common conventions about the number
of summands.

## Provenance

The pinned `Erdos881.erdos_881` asks whether every minimal asymptotic
basis of order k remains a basis of order k+1 after some infinite
deletion. The newer catalogue credits an
[earlier negative answer for k = 17](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000121&version=1).
The description of [open-math-agents PR 173921](https://github.com/lefttosolve2/open-math-agents/pull/173921)
and [reviews 197502](https://github.com/lefttosolve2/open-math-agents/issues/197502)
and [297417](https://github.com/lefttosolve2/open-math-agents/issues/297417)
report a construction using a residue obstruction and a private target
for every nonzero element. The underlying proof code was not read.
The details below were derived independently with that high-level hint.
We make no claim of priority.

## Invariants and stages

Fix N = 2^m, m ≥ 100. Write L = N^200 and M = N^10. The current finite
set S contains 0 and 1, has at most N elements, all at most 10^15 L.
The following residue condition holds modulo M. For every a in S, if
x,y,z are any members of S other than a, then neither of

    x + y = z + a,        x + y + z = 3a

holds modulo M. This follows for S = {0,1} directly. One stage replaces
N by N' = N^16, L by L' = N^3200 and M by M' = N^160 = M·Q, Q = N^150.

Select a in S with 0 < a ≤ N. We extend S to S' satisfying the next stage
invariants. All added members exceed 5·10^6 L. Every integer from
10^14 L to 10^14 L' has a representation as a sum of 2002 members of S'.
There is an integer v above L and at most 5·10^6 L' that cannot be a
sum of 2003 members of S' without a.

At stage i choose a = i if i is positive and belongs to the current set,
and a = 1 otherwise. N ≥ i throughout and no additions at stage i or
later can equal i. Every nonzero element of the union is thus selected.
Its private target v remains private, since all subsequent additions
are larger than v. Because v tends to infinity, any infinite deletion
destroys the order 2003 basis property. Even order 2002 is destroyed,
since adding zero to a putative 2002-sum is allowed when testing against
the set missing only a. This is also a counterexample with 'at most'
in place of 'exactly'.

## Completing a residue set

In the cyclic group of order M take E to consist of both signs of x−a
for x in S other than a. It is symmetric, contains no zero and is
sum-free by the two conditions above. We need an extension D, still
symmetric and sum-free, such that D ∪ (D+D) is the whole group.

A symmetric sum-free set cannot contain a triple adding to zero.
We first arrange that every half of any member lies in the sumset.
Take a maximal symmetric sum-free extension with this property.
If a nonzero z is still uncovered, then 2z cannot belong to the set
and 3z is nonzero. Adding both signs of z preserves sum-freeness,
so there must be a half of z or of −z which the new sumset misses.
By symmetry there is such a half of z. It was itself uncovered before
the extension, since twice an old member cannot equal the missing z.
Iterating m times contradicts the group exponent. Finally 1 is covered,
so the set is nonempty and symmetry puts 0 in its sumset.

Prepare the half condition while the set is small. To cover a half z with
2z in the set, add ±u and ±(z−u). A prospective forbidden triple gives
an equation t u = b with t a signed sum of at most three units. If
t≠0 it has at most two solutions, and there are only O((|D|+1)²)
forbidden choices overall. If t=0 the two new terms contribute 0 or
±z, impossible because 0 and ±z are absent from D. Thus u can even
be prescribed modulo 4. First cover all odd halves by taking u divisible
by 4, so the other new element is odd. Next cover all even halves of
the resulting set by choosing u odd, so both new elements are odd.
No further halves arise. Each round increases size by at most a factor
of 9, small enough since |E| ≤ 2N and M = N^10.

## Random choices preserving the residue condition

Adjoin finitely many random lifts bᵢ+Mωᵢ whose ωᵢ are independent
uniform integers in intervals [0,Wᵢ) of lengths divisible by Q.
Expose the lifts one at a time. A first failure of sparsity forces a
congruence c v + p = q modulo M' with v the new lift, 1 ≤ c ≤ 3,
p the sum of two previous elements and q the sum of three, allowing
zero. A completely cancelled congruence would already have violated
sparsity. Conditioning on previous entries, each fixed pattern has
probability at most 3/Q. The union bound costs at most
9·t (|S|+t+1)^5/Q if t lifts are added to S. The combined size bound
|S|+t ≤ N^16 makes the total probability less than a half.

For each d in D adjoin one such lift with Wᵢ=Q and
bᵢ = 10^7 L + ((a+d) mod M). These representatives are between
10^7 L and 2·10^7 L. Together with a, their pair sums attain every
residue modulo M, because D ∪ (D+D) is the entire group. Every old
or new member except a still has a residue in a+D. In particular
0 is in a+D since 0 is old.

## A dense set of sums from each small sample

Take h = 1000 and s = N^12. For a positive integer b divisible by Q
choose s independent random entries in each of h rows. In h−1 rows
the entries are uniform in [0,b), and in the last row they are uniform
in [0,8hb). We will use b ≤ N^3190.

For any z between hb and 4hb, count the T = s^h ways to select an entry
from each row that sum to z. Each selection succeeds with probability
1/(8hb). Two selections using different last entries have independent
success events, as conditioning on all other rows shows. For different
selections sharing the last entry, condition on all variables except
that entry and an entry in a row where their choices differ. This bounds
the joint probability by 1/(8hb²). At most T/s selections share the last
entry of a given selection. The second moment inequality therefore
bounds the probability of missing z by

    8hb/T + 8h/s.

Averaging over z shows that, with probability greater than a half,
fewer than hb integers are missed in the target interval. Intersect
this event with preservation of the residue condition. Each application
adds at most hs elements. Starting from two such intervals, their
sumsets together cover every integer between 4hb and 6hb, since every
one has at least 2hb candidate decompositions and fewer than 2hb are
lost to the exceptional sets.

## High summands

Write B = N^3190 / 2^20, and P = 3999500000000 B. For each choice of

* b = 2^e N^190 with 0 ≤ e ≤ 3000m−20,
* 999999998 ≤ u ≤ 1999999997,
* 0 ≤ j ≤ 100000000,

take a sample as above. Replace each entry x by M(ub+x), adding MjP in
the distinguished row. Thus all new entries are multiples of M. They
lie between 5·10^6 L and 10^15 L'. There are at most N samples, using
(3000m+1)·10^9·100000001 ≤ 2^m for m ≥ 100. The entire accumulated
size is at most N + M + 1000 N^13 ≤ N^16.

Pair a sample with the sample having the same b,u but j=0. Together
the corresponding 2000-sums cover M(jP+x) whenever

    2000(u+2)b ≤ x ≤ 2000(u+3)b.

These intervals meet end to end as u increases and then b doubles.
Thus every x in [2·10^12 N^190, 4·10^12 B] is covered. The upper
endpoint exceeds P plus the lower endpoint, so the jP translates
continue coverage beyond 10^14 L'/M. Subtracting the two small
representatives of the desired residue from each y between 10^14 L
and 10^14 L' therefore leaves a suitable covered multiple of M.

## Private target

Set v = M · 3999000000000 B + 3a. This is above L and below both
MP and 5·10^6 L'. Every high entry in a representation of v must use
j=0 and is thus at most M · 2000008000 B. Since

    1999 · 2000008000 < 3999000000000,

and all the other entries are at most 10^15 L, a 2003-sum for v
must contain at least 2000 high entries. Remove 2000 of them. The
remaining three entries sum to 3a modulo M. If none equals a,
their differences from a give three members of D with sum zero,
contradicting symmetry and sum-freeness.
