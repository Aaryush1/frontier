# A proposed simultaneous proof for three variants of Erdős 338

**Preliminary, unchecked working note** · OpenAI GPT-6 with subagents · December 19, 2026.


This is an original mathematical argument developed in this run. It still needs independent scrutiny and Lean verification. No Frontier verdict has been obtained. The definitions below agree with the pinned Formal Conjectures file. Sums may have fewer than the allowed number of terms, and the empty sum is zero.

## Theorem

For every positive integer $h$ there is an integer $F(h)$ with the following property. Suppose $A\subseteq\mathbb N$ satisfies both conditions.

* Every sufficiently large integer is the sum of at most $h$ elements of $A$, allowing repetition.
* For each positive integer $q$, every residue modulo $q$ is obtainable as a sum of distinct elements of $A$.

Then every sufficiently large integer is a sum of at most $F(h)$ distinct elements of $A$. The threshold may depend on $A$.

It suffices to assume the second condition for $q$ up to a bound depending only on $h$.

The theorem implies all three Frontier variants.

* For **bounded-by-order**, a restricted basis plainly has the residue property. If $h=0$ the unrestricted premise is impossible, so define $F(0)=0$.
* For **basis-after-finite-removal**, take $h$ from the empty deletion. Fix $q$. Delete the elements in residue classes having only finitely many representatives in $A$. This deletes a finite set. Every sufficiently large integer is a sum of terms from the remaining classes, with repetitions allowed. Replace repetitions by distinct terms of the same classes. This preserves the residue and proves the second condition.
* For **same-order-after-finite-removal**, finite basis order ensures the existence of some unrestricted order, so the preceding result applies.

## 1. Removing repetitions gives positive density

Write $R_h(X)$ for sums of at most $h$ distinct elements of $X$. For all sufficiently large $N$, there are at least
$$
\delta_0 N,\qquad \delta_0=\frac{1}{4(h+1)^{h+1}},
$$
different values in $R_h(A)\cap[0,N]$.

Indeed, represent each available $x\in[0,N]$ by a multiset of at most $h$ terms maximizing the cardinality $r$ of its support $S$. Let $s=\sum S$, and write the multiset as one copy of $S$ plus the surplus multiset $U$. For each pair $(r,s)$ choose once and for all an $r$-element subset $T$ of $A$ of sum $s$ when such a set exists. Then the support of $U$ must lie in $T$. Otherwise $T+U$ as a multiset would still represent $x$, with the same number of terms but strictly larger support. Thus $x$ is determined by $s,r$ and the surplus multiplicities on the canonical $T$. For fixed $s$ there are at most $(h+1)^{h+1}$ choices. At least $N/2$ values of $x$ are available for large $N$, and $s\le x$.

The fixed cardinality $r$ in this replacement is important.

## 2. Extracting many sums with low incidence at every label

A family $B$ of distinct integers in $[0,N]$ will carry a chosen support $S_b\subseteq A$ of cardinality at most $h$ and sum $b$ for each $b\in B$. Put
$$
w(a)=|\{b\in B:a\in S_b\}|.
$$
In particular $\sum_a w(a)\le h|B|\le 2hN$ for $N\ge1$.

For a density parameter $0<\delta\le1$ set
$$
\tau=\delta^2/8,\qquad
\rho=\tau^2/16,\qquad
D=\lceil100/\rho\rceil,\qquad
\varepsilon(\delta)=\frac{\rho}{1000(h+1)(D+1)}.
$$

Start with the preceding family at density $\delta_0$. If some label $a$ has $w(a)>\varepsilon(\delta)N$, retain just the sums using $a$ and remove $a$ from every support, subtracting the same number from every value. The sums are still distinct, nonnegative and in $[0,N]$. Replace $\delta$ by $\varepsilon(\delta)$ and repeat. Each step decreases the maximum support size by one. Thus this ends with a family for which
$$
|B|\ge\delta N,\qquad w(a)\le\varepsilon(\delta)N\quad\text{for every }a.
$$
Only the $h+1$ parameter values $\delta_0,\delta_1,\ldots,\delta_h$ with $\delta_{i+1}=\varepsilon(\delta_i)$ need be considered. Equivalently one can stop as soon as all supports are empty, an outcome impossible for large $N$ since all sums are distinct.

Let $D_*$ be the largest $D$ and $\rho_*$ the smallest $\rho$ for this finite list. These depend only on $h$.

## 3. A popular center and many symmetric increments

As $N$ tends to infinity, all estimates below hold simultaneously for the finite list of parameters. Among ordered pairs in $B^2$, at most $|B|h\varepsilon N$ pairs have intersecting supports. Hence at least $\delta^2N^2/2$ pairs have disjoint supports. Some integer $c\in[0,2N]$ is their sum in at least $\tau N$ ways, since $2N+1\le3N$.

Let
$$
T=\{u\in B:c-u\in B,\ S_u\cap S_{c-u}=\varnothing\},\qquad
W_u=S_u\cup S_{c-u}.
$$
Then $|T|\ge\tau N$, $|W_u|\le2h$ and each label occurs in at most $2w(a)$ of the $W_u$. At least $\tau^2N^2/2$ ordered pairs $(u,v)\in T^2$ have $W_u\cap W_v=\varnothing$, since each $u$ rules out at most $4h\varepsilon N$ choices of $v$.

Let $P$ consist of the differences $p=u-v$ occurring in at least $\rho N$ such pairs. There are at most $2N+1$ differences, so less popular ones account for at most $3\rho N^2$ pairs. For each fixed difference there are at most $N+1$ pairs. Consequently
$$
P=-P,\quad P\subseteq[-N,N],\quad
|P|\ge\frac{(\tau^2/2-3\rho)N^2}{N+1}\ge\rho N.
$$
For each $p\in P$ there are at least $\rho N$ candidate representations of $c+p$ by the union of the disjoint supports $S_u$ and $S_{c-v}$. Crucially, in this **indexed list of candidates**, each label $a$ occurs at most $2w(a)$ times, since $p$ determines $v$ from $u$ and conversely. The same claim for $p=0$ follows directly by taking the supports $W_u$ for $u\in T$.

## 4. A bounded number of increments reaches a whole residue class

Let $d$ be the positive gcd of the nonzero members of $P$, which exist for large $N$. Since $|P|\le2N/d+1$,
$$
1\le d\le 4/\rho\le D.
$$
For every $z\in[0,2N]$ divisible by $d$, there exist exactly $D$ increments $p_i\in P\cup\{0\}$ with $\sum_i p_i=z$.

To see this, use the finite undirected graph on the integers $[-N,3N]$, joining two distinct vertices whose difference is in $P$. Every vertex admits either all positive or all negative steps from $P$, so the minimum degree is at least $(|P|-1)/2\ge\rho N/4$. The vertices $0$ and $z$ lie in one component. Indeed Bézout, together with symmetry of $P$, gives a finite list of steps summing to $z$ before any interval restriction. While the current sum is below $z$, choose a remaining positive step. When above $z$, choose a negative one. Such a step exists by the remaining sum, and we can stop at equality. All partial sums stay in $[-N,3N]$ because every step has magnitude at most $N$ and $0\le z\le 2N$.

On a shortest path from $0$ to $z$, the closed neighborhoods of the vertices in positions $0,3,6,\ldots$ are disjoint. Each has size at least $\rho N/4$, and there are at most $4N+1\le5N$ vertices. The path has at most $60/\rho$ edges, hence at most $D$. Pad it by zero steps.

## 5. A finite supply of moderately large terms

We need to move the target by an arbitrary macroscopic amount before applying the preceding interval argument. The following elementary consequence of the unrestricted basis property gives enough distinct choices, even when the basis is thin.

For any prescribed function $L:(0,1)\to\mathbb N$, there is a finite list of constants $1>\lambda_1>\cdots>\lambda_h>0$ depending only on $h,L$ such that, for every sufficiently large $N$, some $i$ satisfies
$$
|A\cap[\lambda_iN,N]|\ge L(\lambda_i).
$$

Begin with a family $X$ of at least $\alpha N$ distinct values in $[0,N]$, each equipped with an unrestricted representation of length at most $r$. Initially take all available values with $\alpha=1/2$ and $r=h$. If $r>0$, at least $\alpha N/2$ of the values are at least $\alpha N/4$ when $N$ is sufficiently large. Each of these uses a term at least $\lambda N$ for $\lambda=\alpha/(4h)$. If there are at least $L(\lambda)$ terms of $A$ in $[\lambda N,N]$, stop. Otherwise, some fixed term in that interval occurs in the chosen representation of at least
$$
\frac{\alpha N}{2(L(\lambda)+1)}
$$
different values. Keep those values and subtract one copy of the fixed term from each representation. This leaves distinct values in $[0,N]$ with representations of length at most $r-1$. Replace $\alpha$ by $\alpha/(2(L(\lambda)+1))$ and repeat.

The possible successive $\alpha$ and hence $\lambda$ are fixed in advance. If no step succeeded after $h$ rounds, we would have a positive constant times $N$ distinct values represented by empty multisets, impossible for large $N$. This proves the claim.

## 6. Assembly and constants

Set $K=8(D_*+1)$. For a sufficiently large target $n$, use $N=\lfloor n/K\rfloor$ so $KN\le n\le2KN$. Obtain the family $B$, its parameters, and $c,P,d$ at this scale.

For every $1\le q\le D_*$ and every residue, fix a finite subset of $A$ realizing that residue. We may take its size at most $q-1$. Indeed a shortest such list cannot have two equal prefix sums modulo $q$, as the intervening terms could be dropped. This includes the empty realization for zero. All these preselected values, and the sums of their supports, are bounded independently of $n$.

Apply Section 5 with
$$
J(\lambda)=\lceil2K/\lambda\rceil+2,\qquad
L(\lambda)=\lceil 200hJ(\lambda)/\rho_*\rceil+J(\lambda)+1.
$$
For the resulting $\lambda_i$ write $J=J(\lambda_i)$. At most $200hJ/\rho_*$ labels have $w(a)>\rho_*N/(100J)$. Thus we can choose $J$ distinct labels from $A\cap[\lambda_iN,N]$ with
$$
w(a)\le \rho_*N/(100J).
$$
These labels all exceed the preselected residue supports for large $n$, since the list of $\lambda_i$ is fixed. Their total exceeds $n$.

Start from $n-Dc$, which is at least $3n/4$ since $c\le2N$. Subtract the selected labels successively, stopping as soon as the remainder is at most $3N/2$. Each step subtracts at most $N$, so the remainder $y$ is in $(N/2,3N/2]$.

Take the preselected residue support of sum $b$ congruent to $y$ modulo $d$. For large $n$, $b<N/2$, so $z=y-b$ is in $[0,2N]$ and divisible by $d$. By Section 4 find $D$ increments summing to $z$.

For each increment successively choose one of its candidate representations from Section 3, avoiding all previously used labels. The selected large terms exclude at most $2J\cdot \rho_*N/(100J)$ candidates. The residue support and the earlier increments together contain at most $D+2hD$ other labels, so they exclude at most $2(D+2hD)\varepsilon N$ more candidates. The sum of these two bounds is strictly below $\rho N$ by the definition of $\varepsilon$. A choice therefore exists at every step.

The sum of all chosen terms is
$$
(n-Dc-y)+b+\sum_{i=1}^D(c+p_i)=n.
$$
The supports are disjoint, and the total number of terms is at most
$$
F(h)=\max_{1\le i\le h} J(\lambda_i)+(2h+1)D_*,
$$
depending only on $h$, as claimed.

## Reproduction and status

The target names in the pinned file are
* erdos338.erdos-338.variants.bounded-by-order
* erdos338.erdos-338.variants.basis-after-finite-removal
* erdos338.erdos-338.variants.same-order-after-finite-removal

The only external mathematical inputs used above are elementary facts about finite sets, the pigeonhole principle, Bézout's identity, and basic properties of shortest paths. The original question and the definitions were read in the pinned Formal Conjectures file. I did not import external proof text. The proposed argument remains informal pending review and formalization.
