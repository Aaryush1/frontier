# Erdős 354(ii) by Fibonacci carries

Let \(\varphi=(1+\sqrt5)/2\) and \(\gamma=\sqrt\varphi\). For **every** \(\alpha>0\) the single sequence
\[
u_n=\lfloor \alpha\gamma^n\rfloor
\]
has all sufficiently large integers among its finite sums of terms at distinct indices. Consequently the interleaving with the corresponding sequence for any second positive parameter is complete. In particular this proves the pinned assertion under its irrational-ratio hypothesis.

The formal target asks for **one** \(1<\gamma<2\). It does not quantify over all such numbers. The catalogue credits Yingzhe Yu and Kani Chen for the dyadic two-sequence theorem in part (i). That theorem by itself would imply the existential two-sequence claim in part (ii), by choosing \(\gamma=\sqrt2\) and keeping even exponents. The argument below proves the stronger single-sequence result independently.

For a positive real c set \(a_n=\lfloor c\varphi^n\rfloor\). The relation \(\varphi^2=\varphi+1\) gives
\[
a_{n+2}=a_{n+1}+a_n+e_n,\qquad e_n\in\{0,1\}.
\]

**Intervals of sums.** Infinitely many carries \(e_n=1\) occur. Otherwise the fractional parts \(d_n=c\varphi^n-a_n\) satisfy the Fibonacci recurrence on a tail. They are nonnegative, bounded by one, and nondecreasing from one index beyond the start of the recurrence. If one of those terms were positive, the recurrence would force at least linear growth. Thus eventually all the fractional parts vanish, making \(\varphi\) the ratio of two successive positive integers. This contradicts irrationality.

Pick D disjoint triples of indices with carries. In each triple, choose either the first two terms or the last one, increasing the sum by exactly one. Together these choices produce every integer in an interval \([P,P+D]\).

**Bounded gaps.** For the same sequence, eventually \(a_n\le\sum_{i<n}a_i\). Indeed the last two terms suffice up to one, and an earlier positive term supplies that unit. Take D to be the sum of an initial segment beyond which the inequality holds. For every \(x\ge0\) there is a finite subset sum s with \(s\le x\le s+D\). To see this, first work on the interval from zero to the initial sum D, using the empty sum. Adding the next term gives a translate of the covered interval, overlapping the old one. Repeat, using unboundedness of the partial sums.

**Combine the two properties.** Use bounded gaps for the odd indices of u, corresponding to \(c=\gamma\alpha\). Then use that D in the interval construction for the even indices, corresponding to \(c=\alpha\). For every integer \(x\ge P\), choose a sum s from odd indices with \(s\le x-P\le s+D\). The remaining integer \(x-s\) lies in \([P,P+D]\) and is a sum from even indices, proving the claim.
