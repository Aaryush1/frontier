# Quadratic growth is impossible for infinite subset-sum-free sets

The pinned Erdős 876(i) asks whether an infinite increasing sequence of positive integers can have gaps eventually below the index while no term is a sum of distinct smaller terms. The newer Formal Conjectures catalogue credits [PALOMAR-2026-12-08-000003 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000003&version=1) for the negative resolution. The following proof was developed independently. Its core assertion is stronger than the gap obstruction.

**Theorem.** Suppose \(a_0<a_1<\cdots\) are positive integers with \(a_i\le C(i+1)^2\) for every i. Some term is a sum of distinct smaller terms.

## From subcompleteness to a forbidden sum

Write \(\Sigma A\) for the sums of finite subsets of A, including zero. A subset-sum-free sequence must grow faster than every linear function. Indeed, fix K. Translate the finite tail \(a_K,\ldots,a_{n-1}\) by each of the first \(K+1\) initial sums \(\sum_{i<j}a_i\), where \(0\le j\le K\). Any collision between two translates would express a larger tail term as a smaller one plus a nonempty consecutive string of distinct earlier terms. Counting the disjoint translates in the interval from 0 to \(a_n+\sum_{i<K}a_i\) proves the claim.

The sparse part of our proof of [Erdős 344](../e344/Erdos344.md) proves that a strictly increasing sequence growing faster than linearly and bounded above by a quadratic is subcomplete. Its finite subset sums contain a full one-sided infinite arithmetic progression. The formal proof here includes the relevant lemmas directly. We will combine this result with the following assertion, proved below.

**Residue lemma.** For a strictly increasing sequence b with \(b_i\le C(i+1)^2\), there exists Q such that for every \(q>Q\), the residues of \(\Sigma b\) modulo q have a nonzero translational period.

Take \(b_i=a_{3i}\). Its residue lemma also holds, with the same Q, for every superset B of its range. Indeed sums of a disjoint union are the sumset of the two collections of sums, and a period survives addition. Enlarge the range of b by a finite prefix of a representing every attainable subset-sum residue modulo every \(1\le q\le Q\). Such a prefix exists by finiteness, independently of future choices.

For any d, take q the least positive period of the integer pullback of the residues of \(\Sigma B\) modulo d. This q divides d by division with remainder. The residues of \(\Sigma B\) modulo q have trivial stabilizer, since a smaller nonzero period there would act on the pullback modulo d. The residue lemma gives \(q\le Q\). Every omitted term of a is a multiple of q. Indeed adding that term preserves the attainable residues of B modulo q, because those already account for all attainable residues of a. Triviality of the stabilizer forces the term to vanish modulo q.

Choose K large enough so that both sequences \(a_{3(i+K)+1}\) and \(a_{3(i+K)+2}\) avoid B. The first sequence remains superlinear with a quadratic upper bound. Its finite subset sums contain \(x+kd\) for all \(k\ge 0\) by subcompleteness, where \(d>0\). Use the q associated to this d. Both x and every term y of the second sequence are divisible by q. Thus \(y-x\) has a representative s modulo d in the sums of B, bounded uniformly over all \(y\ge x\) by taking one representative for each attainable residue. For sufficiently large y this gives \(y=s+x+kd\) for some \(k\ge0\), a contradiction since the two sets of summands are disjoint and both omit y.

Finally gaps eventually smaller than the index give the required quadratic upper bound by summation.

## Weak addition bound

Call a finite set aperiodic if its only translational period is zero. For nonempty X and \(0\in Y\) in a finite abelian group, if \(X+Y\) is aperiodic, then
\[
2|X|+|Y|\le 2|X+Y|+1.
\]
When Y generates H, X is a nonempty subset of H and \(X+Y\) is proper in H, the bound holds even without the final 1 and without aperiodicity.

For the latter claim, use the standard atom argument. Choose nonempty A in H with \(A+Y\) proper minimizing \(\kappa=|A+Y|-|A|\), breaking ties by minimizing \(|A|\). The negative complement D of \(A+Y\) has \(D+Y\) disjoint from \(-A\), so its expansion is at most \(\kappa\). Thus \(|H|\ge2|A|+\kappa\). If A and a translate intersect but differ, their intersection is smaller with strictly greater expansion. The union therefore has expansion below \(\kappa\), since the sum of the intersection is contained in the intersection of sums. As the union has at most \(2|A|\) elements, its sum with Y remains proper, a contradiction. Hence translates of A are disjoint or equal. As Y generates H and \(A+Y\) is proper, some translate by Y is disjoint from A. Now \(|A+Y|\ge2|A|\) and \(|A+Y|\ge|Y|\), giving \(2\kappa\ge|Y|\).

For the general case, unless \(Y=\{0\}\), there must be an occupied H-coset where \(X+Y\) is incomplete, or else every element of H stabilizes \(X+Y\). Apply the stronger version in that coset, losing nothing in all others.

## Aperiodic subset sums

For a finite set R of m distinct residues with aperiodic subset sums, we claim
\[
m^2\le1000|\Sigma R|.
\]
Induct strongly on m. For \(m\le1000\), use \(R\subseteq\Sigma R\). Otherwise suppose \(|\Sigma R|<m^2/1000\). Start with \(\lfloor m/8\rfloor\) chosen labels, then add \(\lfloor m/9\rfloor\) more greedily. At each stage let X be the subset sums of the chosen labels, T the remaining labels and H the subgroup generated by T. Note that \(0\in X\) and \(|T|\ge3m/4\).

First \(3|H|>4|X|\). By induction on T we have \(|\Sigma R|<2|\Sigma T|\). Therefore X cannot meet two H-cosets, since translating \(\Sigma T\) by one element in each would exceed the bound. Hence \(X\subseteq H\). Aperiodicity implies \(X+\Sigma T\) proper in H, so an element outside this sum gives \(|X|+|\Sigma T|\le|H|\) by disjointness. If \(3|H|\le4|X|\), then \(|X|\ge3|\Sigma T|\), again impossible.

Let \(k=\lfloor4|X|/m\rfloor+1\). Then \(k|T|>3|X|\) and \(km<20|X|\). The k-fold sum of \(\{0\}\cup T\) has more than \(4|X|/3\) elements by repeated application of the strong addition bound, stopping if H is covered. By counting pairs in X, some b there has \(|X\cap(b+X)|\le3|X|/4\). Translation loss \(d(t)=|(t+X)\setminus X|\) is subadditive. Thus some t in T has \(d(t)\ge |X|/(4k)\ge m/80\). Add that label. At least \(m/10\) such steps force a final size above \(m^2/1000\), as desired.

## Proof of the residue lemma

Suppose the residue set of sums of b modulo q is aperiodic. Then the same holds for every subset. Write \(r=\lfloor\sqrt q\rfloor\), \(D=4C+1\), \(J=12000D+1\) and \(M_j=4^jD\). Assume \(q>6000DM_J\).

For \(0\le j<J\), let \(n=2^jr\) and add the labels with indices in \([n,2n)\) to those with indices below n. Partition these n new labels according to their integer quotients on division by q. The growth bound gives at most \(M_j\) classes, each with distinct residues. If their sizes are \(m_i\), set \(P=\sum_i m_i^2\). Then \(n^2\le M_jP\) by Cauchy–Schwarz, so \(r^2\le DP\).

Each class increases the number of attainable residues by at least \(m_i^2/2000-1/2\) by the two bounds just proved. The total increase is at least
\[
P/2000-M_j/2\ge q/(12000D),
\]
using \(q\le3r^2\) and the lower bound assumed for q. Iterating over J scales exceeds q, which is impossible.
