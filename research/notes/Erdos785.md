# A sharp growth bound for additive complements

**Companion to a verified Lean proof.** [Frontier checked](../checks/915410.json) the [formal statement](../attempts/erdos785.erdos-785.variants.chen-conjecture/20261219-aaryush1-915410/solution.lean). This informal exposition is included as a guide. Zihan Zhang gave an [earlier proof](https://arxiv.org/abs/2610.29963), with a [Lean formalization by miraleung](https://github.com/google-deepmind/formal-conjectures/pull/9335).

Let $A,B$ be infinite sets of positive integers and write $A(x),B(x)$ for
their counting functions. Assume that $A+B$ contains all sufficiently large
integers. The claim is that if $A(x)B(x)-x$ fails to tend to infinity, then
$$
\limsup_{x\to\infty}\frac{A(x)B(x)}x\ \ge\ \frac32.
$$

Suppose to the contrary that $A(x)B(x)\le cx$ for all sufficiently large $x$,
where $0<c<3/2$, and $A(L)B(L)\le L+C$ along an unbounded sequence. All limits
below are along this sequence. We will find a short interval on which the
assumed bound is impossible.

## 1. Near-perfect covers by both sums and differences

Fix $N$ such that every integer at least $N$ has a representation. For each
chosen $L$, at most $C+N$ pairs from the two prefixes of length $L$ remain
after choosing one pair representing each integer from $N$ to $L$. In
particular at most $C+N$ pairs have sum above $L$.

Swap the two sets at each $L$ if necessary so that the largest member $M$
of the first prefix is no bigger than the largest member of the second.
Then $M\to\infty$. Each prefix has at most $C+N$ elements above $L-M$,
since pairing such an element with the maximum of the other prefix gives
overflow. Both counting functions are $o(x)$ by the product bound and
infinitude of the opposite set. Consequently
$$
L-o(L)\ \le\ A(L-M)B(L-M)\ \le\ c(L-M),
$$
where $L-M\to\infty$ because both truncated counts tend to infinity.
It follows that eventually $L\ge3M$.

Let $P=A\cap[1,M]$ and $Q=B\cap[1,L-M]$. The loss from dropping the last
few elements of the second prefix is at most $(C+N)|P|=o(M)$. Both maps
$$
(a,b)\mapsto a+b,\qquad (a,b)\mapsto M-a+b
$$
send $P\times Q$ into $[0,L]$. Each is injective away from a bounded
number of pairs. For sums this follows from the bound on extra pairs.
For reflected sums, a collision gives two distinct pairs $(a,b')$ and
$(a',b)$ having equal sum. There are at most $2(C+N)$ pairs involved in
any repeated sum, since each represented value with multiplicity $k\ge2$
uses $k-1$ extra pairs. Thus only $O((C+N)^2)$ pairs can be involved in
collisions of reflected sums. This argument does not require eventual
uniqueness of the representations.

Therefore both multisets cover the integer interval $[0,L]$ up to $o(M)$
holes and repetitions. Integrating any function bounded by one against
either multiset gives the full interval sum up to a uniform $o(M)$ error.
We also have
$$
|P|Q(x)\le cx\quad(x\ge M),\qquad
P(x)Q(x)\ge x-o(M)\quad(0\le x\le L).
$$
For fixed $0<u<1$ this implies $P(uM/2)\ge (u/8)|P|$ for sufficiently
large $M$, by comparing the second inequality at $uM/2$ with the first
at $M$.

## 2. A period of the symmetric short factor

Write $s_p(z)=\sin(2\pi z/p)$ and $s_p^+(z)=s_p(z)$ for $z\ge0$, zero
otherwise. For $M\le p\le2M$ set
$$
F(p)=\sum_{a\in P}\cos(2\pi(a-M/2)/p).
$$
We have $F(2M)\ge0$. If $F(M)\ge0$, take $p=M$. Otherwise choose a zero
of $F$ in the interval by continuity. Define
$$
H(q)=\sum_{a\in P}\big(s_p^+(q-a)+s_p^+(q-(M-a))\big).
$$
Without truncation the same expression is $2F(p)s_p(q-M/2)$ by the
sine addition formula.

If $q\le p/2$, all retained sines are nonnegative. If $p/2\le q\le M$,
every omitted sine is nonpositive, since its argument lies between $-p/2$
and zero. In the latter case the untruncated expression is nonnegative,
either because $F(p)=0$ or because $p=M$ and $q-M/2\in[0,p/2]$.
Thus $H(q)\ge0$ for every $q\le M$.

For $t=p$ or $2p$ with $t\le L$, the two covers give
$$
\sum_{b\in Q}H(t-b)=2\sum_{j=0}^{\lfloor t\rfloor}s_p(t-j)+o(M)=o(M).
$$
To see the last estimate, pair $j$ with $\lfloor t\rfloor-j$. The two
sines cancel up to $2\pi/p$, by the Lipschitz bound and the fact that
$t$ is an integer multiple of $p$. This estimate remains uniform as $p$
varies with $M$.

## 3. Gaps in the long factor

For fixed $0<u<1/2$ put
$$
G(t,u)=\{b\in Q:uM\le t-b\le M-uM\}.
$$
Suppose that the sum of $H(t-b)$ over terms with $t-b\le M$ is $o(M)$.
We claim
$$
|P|\,|G(t,u)|=o(M).
$$

Choose $0<\eta<u/2$. For $q=t-b$ with $b\in G(t,u)$ and each
$a\in P\cap[1,uM/2]$, consider two cases.

* If $q\le p/2$, the retained sine $s_p(q-a)$ has argument in
  $[uM/2,p/2]$.
* If $q>p/2$, the omitted sine $s_p(q-(M-a))$ contributes positively
  upon subtraction from the nonnegative full sum. Its negative argument
  has magnitude in $[uM/2,p/2]$.

In either case the contribution is at least $\eta$ except when the
magnitude is within $\eta M$ of $p/2$. This follows from the elementary
bound $\sin(2\pi z/p)\ge4\min(z,p/2-z)/p$ on $[0,p/2]$.
The two exceptional bands are intervals of length $2\eta M$ in the
original sum and the reflected sum, respectively. They contain at most
$4\eta M+o(M)$ pairs in total. Summing the lower bounds therefore gives
$$
\eta(u/8)|P|\,|G(t,u)|\le o(M)+\eta(4\eta M+o(M)).
$$
First let $M$ tend to infinity and then let $\eta$ tend to zero. This
proves the claim without any assumption that the limiting distribution
of the short factor has no atoms.

The hypothesis of the claim holds for $t=p$. Indeed $H(q)=0$ for $q>M$
when $F(p)=0$, and $q>M$ never occurs for $t=p=M$. It also holds for
$t=2p\le L$ when $F(p)=0$. In the remaining case $p=M$, the additional
terms are those with $b<M$. Their untruncated expression is
$2F(M)s_M(3M/2-b)$. For $b$ within $vM$ of either endpoint $0$ or $M$
its absolute value is at most $16v|P|$. The other $b$ belong to $G(M,v)$
and cost at most $2|P|$ each. Since $|P|Q(M)\le cM$, the total absolute
contribution is at most $16vcM+o(M)$ for each fixed $0<v<1/2$.
Letting $v$ tend to zero proves the hypothesis for $t=2M$ too.

## 4. The sharp constant

If $p\ge3M/2$, take $t=p$. Otherwise take $t=2p$. In both cases
$t\le3M\le L$. Put $z=\max(M,t-M)$. Then $t\ge(3/2)z$.

The pairs representing values up to $t-uM$ have $b\le t-M+uM$ or
$b\in G(t,u)$. Thus
$$
t-uM\le |P|Q(z+uM)+|P|\,|G(t,u)|+o(M)
       \le c(z+uM)+o(M).
$$
Since $z\ge M$, this implies $3/2-c\le(1+c)u+o(1)$. Taking $u$ small
gives the contradiction.
