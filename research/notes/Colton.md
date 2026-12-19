# Counting consecutive refactorable pairs

Write $R(X)$ for the number of nonnegative $n<X$ with both $n$ and $n+1$ positive and divisible by their respective numbers of divisors. The [Lean proof](../attempts/refactorablenumber.infinitely-many-consecutive-refactorable-pairs/20261219-aaryush1-7ab6d9/solution.lean) establishes both bounds below.

* For each positive integer $P$, for all sufficiently large integers $Y$,
  $$R(Y^{2(P+2)})\ge Y^P.$$
* For every natural $X$,
  $$R(X)\le2(\lfloor\sqrt X\rfloor+1).$$

As an informal consequence, the logarithmic growth exponent is exactly $1/2$. For the lower estimate take $Y=\lfloor X^{1/(2P+4)}\rfloor$, then let $P$ grow. The Lean statements are the two explicit inequalities and Colton's infinitude conjecture. See [Frontier's check](../checks/7ab6d9.json).

The existence proof by [hhmm-umr](https://github.com/google-deepmind/formal-conjectures/pull/9289) is registered as [PALOMAR-2026-12-05-000017](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000017&version=1). We use the same general strategy of a three-form squarefree sieve. This version counts the survivors and relates the scales to the desired exponent.

## Choosing the congruences

Choose $s=a+2=2^\ell$ and $2b+1=3^k$ with $s\le 2b+1<2s$. Use the Chinese remainder theorem to impose

$$t\equiv 2^a\pmod{2^{a+1}},\qquad
t+1\equiv3^b\pmod{3^{b+1}}.$$

Choosing $k=\lfloor\log_3\lfloor(\log_2Y)/4\rfloor\rfloor$ and $\ell=\lfloor\log_2(3^k)\rfloor$ makes the modulus $M=2^{a+1}3^{b+1}$ at most $Y$ and gives $Y\le2^{24s}$. The congruences imply $t=2^a u,\ t+1=3^b w,\ t+2=2v$ with $u,v,w$ coprime to six and to each other.

## Counting

With $L=Y^P$, take the first $256L$ choices of $t$ starting one modulus beyond the least nonnegative residue. For each of $t,t+1,t+2$, exclude divisibility by any prime square $p^2$ for $p\ge5$. Only $p<17L$ can matter, since $M\le L$ and $t+2\le(256L+2)M$. Each exclusion costs at most $256L/p^2+1$ points per shift. Summing even over all integers at least five and telescoping $1/p^2\le1/(p-1)-1/p$ gives a total cost at most $3(64L+17L)$. At least $L$ survivors remain. Then $u,v,w$ are squarefree.

Each of $u,v,w$ is at most $Y^{P+2}$, so has at most $s/4$ distinct prime factors for large $s$. Indeed, fewer than $2^{192(P+2)}$ primes lie below that cutoff, and at most $s/8$ factors can be larger since $Y\le2^{24s}$. The cutoff is fixed with $P$.

## Divisor counts

Take $n=t(t+2)$. Squarefreeness gives

$$\tau(n)=2^{\ell+\omega(u)+\omega(v)},\qquad \tau(n+1)=3^{k+\omega(w)}.$$

The exponents are at most $a+1$ and $2b$ respectively. Both divisibility conditions follow, and distinct survivors yield distinct $n$ below $Y^{2(P+2)}$.

For the upper bound, the odd member of any such pair must have odd divisor count. Every exponent in its prime factorization is therefore even. Each square below or equal to $X$ contributes at most two candidate pairs.
