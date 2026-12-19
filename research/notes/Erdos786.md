# Dense sets have equal products of different lengths

Both parts of Erdős 786 have negative answers. The pinned catalogue still marks them open. Earlier public contributions include the following.

- [declangessel's Formal Conjectures PR 5299](https://github.com/google-deepmind/formal-conjectures/pull/5299) records a Lean proof of the stronger natural density bound 7/8 in part (i). It also notes that Erdős attributed a stronger unpublished negative result to Ruzsa in 1980.
- [max-otc's issue 8589](https://github.com/google-deepmind/formal-conjectures/issues/8589) records [Shisheng Li's result](https://arxiv.org/abs/2609.37471) for part (ii), which holds for every sufficiently large cutoff, and links the [Lean formalization by daizisheng](https://github.com/daizisheng/erdos-786/tree/496a7cc69e5d2c5c113e08ca184b706e1dd7d76f/lean).
- [max-otc's PR 8607](https://github.com/google-deepmind/formal-conjectures/pull/8607) proposes both catalogue updates together.

The following independently developed proof uses one finite obstruction for both targets. It makes no claim of priority.

**Theorem.** There is a constant \(\delta>0\) such that for all sufficiently large integers h, writing \(N=16^{64h}\), every set \(A\subseteq[1,N]\) with \(|A|\ge (1-\delta)N\) contains two finite subsets of different cardinalities with equal products.

We produce sets of **distinct** factors on each side. Cancelling any common factors leaves the difference in cardinalities unchanged. This also rules out the version requiring the equal-length property when repetitions are allowed.

## Good multipliers and bad primes

For a positive integer a let \(m(a)\) count the integers \(1\le n\le N/a\) for which \(an\notin A\). Call a **K-good** if \(Ka\,m(a)\le N\). Put
\[
K_0=10^6,\qquad K_{i+1}=10^{10}K_i^2.
\]
We will assume that 1 is \(K_{10}\)-good, so the theorem holds with \(\delta=1/K_{10}\).

The key estimate is that if a is \(10^{10}K^2\)-good, then every finite set P of primes p for which ap is not K-good satisfies
\[
\sum_{p\in P}\frac1p\le 10^{-8}.
\]

Indeed write \(Y=\sum_{p\in P}1/p\), and let \(r(n)\) count primes from P dividing n. Summing \(r(n)\) over the missed indices for a gives \(\sum_{p\in P}m(ap)\ge NY/(Ka)\). On the other hand
\[
\sum_{1\le n\le N/a} r(n)^2\le\frac Na(Y+Y^2).
\]
To see this, expand the square. A prime p divides at most \(N/(ap)\) indices, and distinct primes p and q divide simultaneously at most \(N/(apq)\). By Cauchy–Schwarz,
\[
\left(\frac{NY}{Ka}\right)^2
 \le m(a)\frac Na(Y+Y^2)
 \le \frac{N^2}{10^{10}K^2a^2}(Y+Y^2).
\]
This gives the claimed estimate, including the case \(Y=0\).

## Prime intervals

Put \(Q=16^h\), \(N=Q^{64}\), \(M=Q^{10}\) and \(T=Q^{20}\). For all sufficiently large h and all \(h\le j<10h\), the prime interval
\[
I_j=\{p\text{ prime}\mid16^j<p\le16^{j+1}\}
\]
has reciprocal mass at least \(1/(10^6h)\). Write \(\vartheta(x)=\sum_{p\le x}\log p\). Chebyshev's bounds give \(\vartheta(x)\le 3x\) and \(\vartheta(16x)\ge4x\) for large x. With \(x=16^j\), the logarithm sum on \(I_j\) is therefore at least x, while \(p\log p\le2400hx\) throughout the interval.

We will exclude unions P of at most three sets of bad primes as above, considering only primes at most N. Their total reciprocal mass is at most \(3\cdot10^{-8}\). Given h consecutive bins and an offset \(d\ge0\) for which the original and shifted bins lie in the stated range, some original \(I_j\) and its shifted \(I_{j+d}\) both contain primes outside P. Otherwise at least half of the h original bins are entirely excluded, or at least half the h shifted bins are entirely excluded. Either would cost more reciprocal mass than available.

## Representing a ratio

Write \(R(a,b,\ell)\) if for every finite forbidden set F of size at most \(T-2\ell\), one can choose subsets S and U of A avoiding F, with
\[
|S|=|U|\le\ell,\qquad a\prod S=b\prod U.
\]

This property composes under multiplication of the ratios, adding their length bounds. For the second choice add all factors of the first choice to the forbidden set. Then the unions of the two left sets and the two right sets give the desired products. This is how we ensure distinctness through the construction.

First suppose \(b\le a\le4096b\) and \(a\le M^2\), with both multipliers \(K_0\)-good. Then \(R(a,b,1)\) holds. Choose \(1\le n\le N/a\) with \(bn,an\in A\) and both outside F, using those two singletons. At most
\[
m(a)+m(b)+2|F|\le\frac{4097N}{10^6 a}+2T
\]
indices fail. This is smaller than \(\lfloor N/a\rfloor\), since \(N\ge100TM^2\).

Now suppose a and b are \(K_1\)-good, \(b\le a\le M\) and \(a\le16^L b\), where \(0\le L\le8h\). We claim \(R(a,b,L+1)\). Induct on L. The case \(L\le1\) follows from the previous paragraph. For \(L=i+1\), \(i\ge1\), it suffices to handle \(16^i b<a\), since otherwise the previous induction step works.

Exclude primes p for which p is not \(K_1\)-good or either ap or bp is not \(K_0\)-good. Use the paired intervals with \(h\le j<2h\) and offset \(d=i-1\). They give primes q and r outside the excluded set satisfying
\[
q\le r\le16^i q,\qquad 16^i q\le256r,\qquad q,r\le M.
\]
For offset zero take \(q=r\). Thus \(br\le aq\le4096br\) and \(aq\le M^2\). The close-ratio argument gives \(R(aq,br,1)\), and induction gives \(R(r,q,i+1)\). Multiply, then cancel qr to prove the claim.

## A member made up of small good primes

Starting at \(a=1\), perform eight steps, each multiplying the current a by a prime p from \((Q^7,Q^8]\). At step j, now numbered 1 through 8, require p to be \(K_1\)-good and the new product ap to be \(K_{10-j}\)-good. By the bad-prime estimate the exclusions cost at most \(2\cdot10^{-8}\) in reciprocal mass. The h consecutive bins in this interval offer at least \(10^{-6}\). Thus every step is possible.

The resulting product a lies in \([Q^{56},N]\), is \(K_2\)-good, and has only \(K_1\)-good prime factors at most \(Q^8\). Among the integers from 1 to \(\lfloor N/a\rfloor\), at most \(N/(K_2a)\) have am outside A. At most \(10^{-8}N/a\) have any prime factor failing the \(K_1\)-good test, by applying the bad-prime estimate to 1 and summing the bounds for multiples. Since \(\lfloor N/a\rfloor\ge N/(2a)\), some m avoids both exclusions. As \(m\le Q^8\), the integer \(y=am\) belongs to A and every prime factor of y is \(K_1\)-good and at most \(Q^8\).

There are at most \(256h\) prime factors of y counted with multiplicity, since \(y\le2^{256h}\). Each factor p satisfies \(R(p,1,8h+1)\). By composition this gives \(R(y,1,256h(8h+1))\). The bound \(1+2\cdot256h(8h+1)\le T\) allows us to forbid y itself. Inserting y into the left set now gives two subsets of A with equal products and different cardinalities.

## The two consequences

For part (i) take \(\epsilon=1/(2K_{10})\). A natural density above \(1-\epsilon\) gives too few misses at the cutoffs in the theorem. For part (ii) a sequence of sets with the asserted sizes likewise gives too few misses, since the permitted extra endpoint \(N+1\) changes the count by at most one. The formal proofs use precisely these cutoffs and retain the extra endpoint.
