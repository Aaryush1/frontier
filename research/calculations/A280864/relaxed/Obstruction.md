# A280864 and the limits of support arguments

This does **not** decide A280864. It gives a counterexample to weakening global greedy comparisons to support comparisons, even with the usual fresh-prime growth bound.

Let B_i denote the set of primes newly introduced at position i. The support of a term is B_(i−1) ∪ B_i. A sufficient and necessary run condition is that each new set is disjoint from both preceding sets. At step i the required set is B_(i−1) and the forbidden set is B_(i−2). Write r for the product of the required set, and Q for the least prime not yet seen anywhere before the step. In the genuine greedy sequence rQ is eligible and unused, hence a_i/r ≤ Q.

## Construction

Any finite genuine greedy prefix can be continued to an injective positive sequence satisfying all of the following.

* All prime runs have length two. Within each exact support, the terms are taken in increasing order, with no skipped terms.
* The omissions consist exactly of a tail of the positive powers of 3.
* Eventually every fresh prime q debuts as q and is immediately followed by 2q. The fresh primes arrive in increasing order.
* Every sufficiently late pure power of a prime other than 3 starts a run. Every sufficiently late term with support {3,q} ends both runs.
* Eventually a_i/r ≤ Q, strictly unless the term is the fresh prime Q itself. Every fixed bounded collection of greedy comparisons is satisfied eventually.

For an explicit initial segment, take the genuine greedy sequence through zero-based position 26, value 45 after 30. Then B_26 is empty, B_25={3,5}, all primes through 17 have appeared, and the only powers of 3 seen are 3 and 9. For any other finite prefix, first append new sets {s}, {t}, {3,w}, ∅ with three fresh, distinct primes s,t,w greater than 3. This gives the same form of boundary. If 5 has not appeared, choose s=5. As the prefix has at least the initial 1 and 2, the primes 2,3,5 are now all old. For all appended terms always take the least unused term of the specified exact support, which exists by taking powers of its squarefree product. The original prefix also used this order by greed.

Starting at a boundary B=∅ with its predecessor {3}∪T_old, adjoin the four new sets

    A, {r₀}, {3}∪T, ∅

where A and T are disjoint nonempty finite sets of primes other than 3, A avoids T_old, and the prime r₀ is outside A,T,{3}. All distance-one and distance-two disjointness conditions hold. The four successive supports are

    A, A∪{r₀}, {3,r₀}∪T, {3}∪T.

No support equals {3}. A pure outsider power must occur in the first position, and a support {3,q} in the fourth. To include all other supports infinitely often, enumerate all nonempty outsider sets U, for example by increasing squarefree product. For each U request a block having A=U and a block having T=U, using arbitrary fixed singleton auxiliary sets and a spare r₀. Repeat the first k requests for k=1,2,3,... . This last repetition is essential.

## Meeting the fresh-prime bound

Before each requested block, insert one or more buffer blocks. Each buffer introduces the current least unseen prime q with A={q}, r₀=2. Its T comes only from old primes. The first two terms are exactly q,2q. Choose a squarefree d with

    q/1000 < d < q/3,    gcd(d,6)=1,

whose numbers 6d and 3d are both still unused. Prefer d also coprime to the product of the pending A. Set T=supp(d). Since all primes dividing d are smaller than q, these are old primes. The last two terms are exactly 6d and 3d. Their multipliers are 3d and 1. If no such d is available, use T equal to the singleton consisting of the immediately preceding prime and temporarily drop the multiplier requirement; this fallback is needed only finitely often.

Indeed the number of terms used before the q buffer is bounded by 8π(q)+O(1), since there is at most one requested block per buffer. Thus at most O(π(q)) choices of d are excluded by prior terms. For each fixed integer M divisible by 6 there are at least c_M q squarefree d in that interval congruent to 1 modulo M, for sufficiently large q. To see this, count the arithmetic progression and remove the terms divisible by ℓ² for primes ℓ≤√q not dividing M. Each removes at most its 1/ℓ² share plus one by the Chinese remainder theorem; primes dividing M remove none. The sum of the shares is below 1 (even summing over all integers ≥5 gives at most 1/4). The O(√q) error is negligible. Taking M=6 and π(q)=o(q) proves eventual availability, and taking M also divisible by a fixed pending A proves that pending A eventually avoids T.

After a buffer, execute the pending block only if its primes are all old, A avoids the preceding T, and its four least unused exact-support terms are all below the next fresh prime. If necessary, insert more buffers. While any particular request waits, all four of its least unused terms eventually stabilize: the buffer supports have squarefree products tending to infinity, since d>q/1000. Thus every request is met. This proves every stated property, including the bounded-comparison property because each fixed integer is eventually used or is a power of 3, which is always blocked after the boundary.

## Additional necessary greedy conditions

For any genuine omitted support S, if a late empty-required step selected an even squarefree term t avoiding S, then t starts its entire support. The next term is forced to be 2t, since t is consumed and 2t has the same support and cannot already have occurred. This ends every run, exposing the omission immediately. Thus such a t is impossible. For S={3}, an empty-required step cannot select 4q for an odd prime q>3 either: the ensuing source {2,q} has 2q and 4q used, and 8q unused by support order. Either 6q or 8q is selected, exposing a singleton 3 or an empty set after a source avoiding 3. Both are impossible.

For S={3}, consider any sufficiently late fresh prime q>3. Its first two appearances are q,2q. At its third appearance it must start q. If q is the only newcomer, then the previous new set must contain 3. Otherwise the next required set is {q}, with 3 allowed, and 3q is the least unused multiple, forcing 3 to start alone. If q is not the only newcomer, deleting the other newcomers shows rq has been used before, so r=1 or 2. For r=2, 4q is a strictly smaller eligible unused candidate unless the proposed term is 4q itself, which has no other newcomer. For r=1, an even term would force the unused eligible 4q to be chosen first, which is impossible as shown above. Then the term must be q times a single other prime s≥5 by the same divisor argument and the forbidden factor 3. Then 2qs follows immediately. Hence before the fresh frontier reaches 5q, the only possibility for a third appearance is a singleton q arriving after a set containing 3. This is a stricter condition than the relaxed construction.

Run `python3 obstruction.py` here to generate 1,500 buffer blocks from the true prefix. The output in obstruction.log records the finite sample and the number of fulfilled requests. Every finite sample is illustrative only. The proof of eventual scheduling is the density argument above.
