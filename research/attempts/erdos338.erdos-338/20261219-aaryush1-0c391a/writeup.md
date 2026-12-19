# A local criterion for restricted additive bases

Let $A$ be a set of nonnegative integers. An ordinary basis of order at most $h$ represents every sufficiently large integer by a sum of at most $h$ members of $A$, with repetitions allowed. A restricted basis must do so with distinct members. The order of the restricted basis may differ from $h$.

## The criterion

For an ordinary basis $A$, the following are equivalent.

1. $A$ has finite restricted order.
2. For every $d\ge1$, every residue modulo $d$ is a sum of distinct elements of $A$.

Moreover, if the ordinary order is at most $h$, then a bound depending on $h$ alone suffices for the restricted order whenever it exists. In the proof, only moduli up to a bound depending on $h$ are needed.

For example, take Bateman’s construction from the pinned problem file with modulus three and adjoin zero. This gives $3\mathbb N\cup\{1\}$. This is an ordinary basis of order at most three. It misses residue $2$ modulo $3$ among its distinct sums. Adjoining $2$ gives a restricted basis of order at most two, even though removing the finite set $\{1,2\}$ then destroys the ordinary basis property.

The first implication follows by taking a large integer in each residue class and using its restricted representation. We prove the converse. The key is to obtain many distinct short sums with low overlap among their supports, then to use popular sums to build a short walk to any required multiple of a small modulus.

## 1. Many distinct sums and low overlap

Fix $h\ge1$ and a large integer $N$. Represent each available $x\in[0,N]$ by a multiset of at most $h$ terms maximizing the cardinality $r$ of its support $S$. Write $s=\sum S$. The original multiset consists of one copy of $S$ and a surplus multiset $U$. For each possible pair $(r,s)$, fix a canonical $r$-element subset $T$ of $A$ summing to $s$.

Every element of $U$ lies in $T$. Otherwise one copy of $T$ together with $U$ represents $x$ with the same number of terms and strictly larger support. Thus $s$, $r$ and the surplus multiplicities on $T$ determine $x$. For a fixed $s$ these allow at most $(h+1)^{h+1}$ possibilities. At least $N/2$ values of $x$ are available for all sufficiently large $N$. Consequently there is a family $B\subseteq[0,N]$ of at least $N/(2(h+1)^{h+1})$ distinct sums with selected supports $S_b\subseteq A$ of at most $h$ distinct terms.

Write $w(x)=|\{b\in B:x\in S_b\}|$. We have $\sum_x w(x)\le h|B|\le2hN$. For a positive integer $a$ set
$$
p_a=16a^2,\qquad R_a=16p_a^2,\qquad D_a=100R_a,\qquad
e_a=1000R_a(h+1)(D_a+1).
$$
Start with $a=2(h+1)^{h+1}$. Whenever a label $x$ occurs in more than $N/e_a$ supports, retain only those sums using $x$ and remove $x$ from all their supports. This subtracts a single constant from all retained sums, preserving distinctness and keeping them in $[0,N]$. Replace $a$ by $e_a$ and recompute the weights. Each step decreases the maximum support size. We eventually have
$$
N\le a|B|,\qquad e_aw(x)\le N\quad\text{for every }x.
$$
Only finitely many values of $a$ arise, bounded by an integer $L$ depending on $h$ alone. Write $R_*=R_L$ and $D_*=D_L$.

## 2. A dense set of popular sums

Call an ordered pair $(u,v)\in B^2$ admissible when $S_u$ and $S_v$ are disjoint. For each $u$ at most $hN/e_a\le |B|/2$ partners are excluded. At least $|B|^2/2$ pairs are admissible.

Let $Q$ consist of those $q\in[0,2N]$ attained as $u+v$ by at least $N/p_a$ admissible pairs. Since each sum has at most $N+1$ ordered representations, we have $p_a|Q|\ge N$. Indeed, if $p_a|Q|<N$, multiplying the total pair count by $p_a$ gives an upper bound of $(2N+1)N+N(N+1)\le5N^2$, contradicting the lower bound $p_a|B|^2/2\ge8N^2$.

For any set $W$ of forbidden labels satisfying
$$
2p_a\sum_{x\in W} w(x)<N,
$$
every $q\in Q$ has a representation by at most $2h$ distinct labels outside $W$. Each label $x$ rules out at most $2w(x)$ candidate pairs for this fixed $q$, since either coordinate determines the other.

## 3. A center with many symmetric displacements

Choose $C\in[0,4N]$ maximizing the number of ordered representations $C=q+q'$ with $q,q'\in Q$. Put $T=\{q\in Q:C-q\in Q\}$. Then
$$
R_a|T|\ge 16p_a^2\,\frac{|Q|^2}{4N+1}\ge2N.
$$
Fix $q_0\in T$ and let $P=\{\pm(q-q_0):q\in T\}$. This is a symmetric subset of $[-2N,2N]$ containing zero, with $R_a|P|\ge2N$. For each $p\in P$, the number $C+p$ is a sum of two members of $Q$. For instance, $C+q-q_0=q+(C-q_0)$. We will choose the two representations separately, excluding the labels of the first when selecting the second.

## 4. A short walk reaches an entire residue class

Let $M=2N$ and $R=R_a$, with $M\ge4R$. For any list of $4R$ centers $x_i$ in $[0,M]$, two of the translates $x_i+P$ intersect. Indeed, they all lie in $[-M,2M]$ and their cardinalities sum to at least $4M>3M+1$. Applied to centers $0,\ldots,4R-1$, this gives $d\in P-P$ with $1\le d\le4R$.

We claim that every $z\in[0,M]$ divisible by $d$ is a sum of at most $100R$ elements of $P$. Suppose otherwise. For each $0\le i<4R$, let $x_i$ be the first nonnegative multiple of $d$ that cannot be reached using at most $4i$ terms of $P$. It exists and satisfies $0<x_i\le z$. Its predecessor $x_i-d$ is reachable with at most $4i$ terms. Since $d\in P-P$ and $P=-P$, two additional terms suffice to reach $x_i$.

By the translate count, some $x_i+P$ and $x_j+P$ intersect with $i<j$. Then $x_j-x_i\in P-P$, so $x_j$ is reachable with at most $4i+4\le4j$ terms. This contradicts the choice of $x_j$. Padding by zero gives exactly $D_a=100R$ increments from $P$.

## 5. A reserve of moderately large terms

We need a bounded number of distinct labels which move an arbitrary target within range of the preceding walk. First observe that, for any function $H$ from positive integers to positive integers, there is a finite list of positive integers $m$ depending only on $h,H$ such that for every sufficiently large $N$ at least one $m$ on the list satisfies
$$
|A\cap[N/m,N]|\ge H(m).
$$

Write $U_k$ for the values in $[0,N]$ representable by at most $k$ terms of $A$ with repetitions allowed. Suppose $N\le b|U_k|$, initially with $b=2$ and $k=h$. For $k\ge1$ put $m=2bk$ and $V_m=A\cap[N/m,N]$. Every represented value above $N/(2b)$ uses a term in $V_m$. Removing that term gives a value in $U_{k-1}$, so
$$
|U_k|\le \left\lfloor\frac{N}{2b}\right\rfloor+1+|V_m|\,|U_{k-1}|.
$$
If $|V_m|<H(m)$ and $N\ge4b$, it follows that $N\le4bH(m)|U_{k-1}|$. Repeat with the new value $4bH(m)$ for $b$. All parameters in the $h$ rounds are fixed in advance. Failure at every round would leave a positive fraction of $N$ distinct values represented by empty multisets, which is impossible for large $N$.

Set $K=4D_*+2$, $J_m=2Km$ and $H(m)=200hR_*J_m+J_m+hR_*$. Since $\sum_x w(x)\le2hN$, at most $200hR_*J_m$ labels have $w(x)>N/(100R_*J_m)$. For a suitable $m$ on the finite list we can select $J_m$ distinct labels in $[N/m,N]$ with weights at most this threshold. They exceed any fixed cutoff when $N$ is sufficiently large. Their sum is at least $2KN$.

For any $y\in[2N,2KN]$, subtract these labels one by one until the remainder is at most $2N$. It is at least $N$, as the last term is at most $N$. The set $U$ used in this way has size at most $J=\max_m J_m$ and satisfies $100R_*\sum_{x\in U}w(x)\le N$.

## 6. Assemble the representation

For each $1\le d\le D_*$ and residue modulo $d$, fix a smallest finite subset of $A$ representing it. Each such set has at most $d$ terms. In a shortest representation, the partial sums in increasing order of the labels cannot have the same residue at two distinct positions, since the intervening labels could then be omitted. Choose a constant $B_0$ bounding all the selected sums.

Given a sufficiently large target $n$, take $N=\lfloor n/K\rfloor$. Then $KN\le n\le2KN$. Choose $B,a,Q,C,P,d$ as above at this scale. The target $y=n-D_aC$ lies in $[2N,2KN]$. Apply Section 5 with cutoff $B_0$ to obtain $U$ and remainder $w=y-\sum U\in[N,2N]$. Take the preselected residue set $V$ with $\sum V\equiv w\pmod d$. It is disjoint from $U$ and $\sum V\le B_0\le N$. Hence $z=w-\sum V$ is a multiple of $d$ in $[0,2N]$.

Write $z$ as $D_a$ increments from $P$. The displaced centers $C+p_i$ sum to $D_aC+z$ and split into $2D_a$ members of $Q$. Realize those popular sums successively, forbidding $U$, $V$ and all labels used earlier. The forbidden labels other than $U$ number at most $(4h+1)(D_a+1)$, so their total weight is at most $N/(100p_a)$ by the choice of $e_a$. The labels of $U$ have total weight at most $N/(100R_*)\le N/(100p_a)$. The inequality of Section 2 therefore holds throughout.

All terms are distinct and their sum is $\sum U+\sum V+D_a C+z=n$. The number of terms is at most $J+(4h+1)D_*$, depending only on $h$. This proves the converse and the uniform bound.

## Finite deletions

If $A$ remains an ordinary basis after every finite deletion, fix a modulus $d$ and delete the residue classes containing only finitely many members of $A$. The remaining set is an ordinary basis. Represent a sufficiently large number in a requested residue class and replace any repeated summands by distinct representatives in the same classes. This gives the residue criterion. In particular the conclusion holds when every finite deletion leaves exactly the same order.

## Formal scope

The attached file `criterion.lean` imports the pinned definitions of `HasOrder` and `HasRestrictedOrder`. Its theorem `OpenProblemsAttempt.residue_criterion` states the equivalence above with condition 2 written out explicitly. This file compiles separately with Lean 4.33.1. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

The upstream declaration `Erdos338.erdos_338.answer` is an unfilled placeholder. This argument proposes condition 2 for that placeholder and leaves the imported module unchanged. Frontier treats this answer-required submission as a writeup and does not issue a proof verdict for the attached Lean file. The finite-deletion deduction above is included for context. The attached theorem concerns the equivalence itself.
