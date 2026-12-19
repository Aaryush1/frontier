# Weighted sum for A079727, part 3

**The complete proof passed Frontier’s checker.** This informal note describes an earlier version of the argument. See the [Lean source](../../attempts/oeisa79727.conjecture3/20261219-aaryush1-83ff9b/solution.lean) and [verdict](../../checks/83ff9b.json). The final proof uses reflection at a negative block instead of computing the harmonic sum in the boundary term.

Let $p>3$ with $p\equiv3,5,6\pmod7$, $m=(p-1)/2$, $N=(p^2-1)/2=pm+m$. Use the free quadratic algebra with generator $x$ satisfying $x^2=3x-4$, over $\mathbb Z/p^a\mathbb Z$ for the needed $a$. Write $\lambda=x^2$, $\mu=1-\lambda=(3-x)^2$. We have $\lambda\mu=16$, $(1-x)^2=x-3$, $x^p=3-x$ and $\lambda^p=\mu$ mod $p$ by nonsplitting. All expressions with a division below have invertible denominators in the indicated algebra. The special case $p=3$ can be checked by the kernel.

Use $C_i=\binom{2i}i$ and
$$
P(z)=\sum_{i=0}^m\binom mi^2 z^i,\quad
D(z)=\sum_{k=0}^N(-1)^k\binom Nk\binom{N+k}k z^k,\quad
Q(z)=\sum_{k=0}^N\binom Nk^2 z^k.
$$
Thus $D(z)$ is CentralSquare.D N applied to $-z$, with the minus sign included in the derivative here. Our shift variable is the argument $z$ displayed above.

## Two finite Wronskians in characteristic p

Let $P_i=\binom mi^2$,
$$
J(z)=\sum_{i=0}^m P_i z^i \sum_{r=1}^i\frac1{2r-1},\quad
f(z)=4\sum_{i=0}^m P_i z^i (H_{2i}-H_i).
$$
The nonsplit lemma gives $P(\lambda)=0$, since $P_i=C_i^2/16^i=(-1)^i\binom mi\binom{m+i}i$ mod $p$. By Pfaff symmetry $P(1-z)=(-1)^m P(z)$, hence $P(\mu)=0$ and $P'(\mu)=-(-1)^m P'(\lambda)$.

Put $Lh=(z(1-z)h')'-h/4$. Coefficients give
$$
LP=0,\quad LJ=zP'/2+P/4,\qquad Lf=P-2(1-z)P'.
$$
Indeed $(i+1)^2 P_{i+1}=(i+1/2)^2P_i$. The increments of the harmonic multipliers are $1/(2i+1)$ and $4/(2i+1)-2/(i+1)$. The last coefficient at $i=m$ on the right vanishes because $2m+1=0$.

Apply $[z(1-z)(P Y'-Y P')]'=P LY-Y LP$. Antiderivatives differ by polynomials of degree at most $p$ in the kernel of differentiation. Matching their constant term and coefficient of $z^p$ gives
$$
z(1-z)(P J'-J P')=(zP^2-z^p)/4,
$$
$$
z(1-z)(P f'-f P')=1-z^p-(1-z)P^2.
$$
The highest degree terms of the left sides vanish since the Wronskian cancels at degree $2m-1$. Evaluating the first equation at $\mu$ and the second at $\lambda$ gives
$$
J(\mu) P'(\mu)=1/(4\mu),\qquad f(\lambda) P'(\lambda)=-1/\mu.
$$
Only these products are needed. In particular one never divides by $P'$.

## Three coefficient facts modulo p²

For $0\le k\le N$ write $k=pt+i$, $0\le i<p$. Terms with $i>m$ vanish modulo $p^2$ in $D,Q$ because both binomial factors are divisible by $p$ by Lucas. The coefficient of $D$ is denoted by $d_k$.

1. The exact recurrences for $V_k=(-4)^k\binom Nk$, $W_k=4^k\binom{N+k}k$ give
$$
V_k=C_k\prod_{r=1}^k(1-p^2/(2r-1)),\qquad
W_k=C_k\prod_{r=1}^k(1+p^2/(2r-1)).
$$
No $2r-1$ is a multiple of $p^2$. Thus cancellation of a possible single $p$ makes each displayed factor $1$ modulo $p$. Adding and multiplying shows $V_k+W_k=2C_k$, $V_kW_k=C_k^2$ modulo $p^2$. This is also accessible by the existing vw_succ and vw_props proof for unit indices. At the exceptional indices one can avoid all rational products as explained below.

2. For $i\le m$, the multiples of $p$ among $2r-1$ with $r\le k$ are exactly $p,3p,\ldots,(2t-1)p$. Consequently
$$
[ z^k ](Q-D) = -2p P_i P_t \sum_{r=1}^t (2r-1)^{-1} \pmod{p^2}.
$$
Indeed $[z^k]Q=V_k^2/16^k$, $d_k=V_kW_k/16^k$, and $C_k^2/16^k=P_iP_t$ modulo $p$ by Lucas. Thus
$$
Q(z)-D(z)=-2p P(z)J(z^p) \pmod{p^2}.
$$
Here and below a polynomial over the prime field multiplied by $p$ can have any coefficient lifts.

3. Within the t-th block the recurrence for $d_{pt+i}$ has ratio
$$
\frac{(pt+i+1/2)^2-p^4/4}{(pt+i+1)^2}.
$$
For $i<m$ this is the ratio for $C_i^2/16^i$, times $1+pt(4/(2i+1)-2/(i+1))$ modulo $p^2$. Therefore
$$
D(z)= D_m(-z)\sum_{t=0}^m d_{pt} z^{pt} + p f(z) z^p P'(z^p)\pmod{p^2},
$$
where $D_m(-z)=\sum_{i=0}^m (-1)^i\binom mi\binom{m+i}i z^i$ in the notation of CentralSquare. For the correction term only $d_{pt}\equiv P_t\pmod p$ is required.

## Direct integral products (no shifted factorials needed)

Define $e_r=\gcd(p,2r-1)$ for $1\le r\le N$, $u_r=(2r-1)/e_r$, $v_r=p^2/e_r$. These are positive integers, $u_r$ prime to $p$, and $v_r$ divisible by $p$. For either sign, prove by induction over $k$ in the integers
$$
V_k \prod_{r\le k}u_r = C_k \prod_{r\le k}(u_r-v_r),\quad
W_k \prod_{r\le k}u_r = C_k \prod_{r\le k}(u_r+v_r).
$$
At the inductive step multiply by the positive integer $k+1$ and $e_{k+1}$, and use the three binomial recurrences. The initial case is trivial. Reduction now cancels only units, and a product of $1\pm v_r/u_r$ is $1\pm\sum_{r\le k}v_r/u_r$ modulo $p^2$. The terms for $e_r=1$ contribute zero. This is the preferred route in Lean.

## Differentiating the exact Landen identity

Since $D_m(-\lambda)$ and $\sum_t d_{pt}\lambda^{pt}$ vanish modulo $p$, fact 3 gives
$$
D(\lambda)=p f(\lambda)\mu P'(\mu)=(-1)^m p=:d \pmod {p^2}.
$$
Modulo $p$, $D(z)=Q(z)=P(z)P(z^p)$, so $p$ divides both $D'(\lambda),Q'(\lambda)$. Fact 2 and the first Wronskian give
$$
Q(\lambda)=D(\lambda),\qquad
Q'(\lambda)-D'(\lambda)=-2p P'(\lambda)J(\mu)=d/(2\mu).
$$

The exact coefficient identity for $Q(X^2)$ from the Landen proof combined with fact 1 gives, modulo $p^2$,
$$
2Q(X^2)=(1-X)^{p^2-1}\left[Q(g(X))+D(g(X))\right],
\qquad g(X)=\frac{-4X}{(1-X)^2}.
$$
In Lean the most economical way to differentiate this at $X=x$ is to evaluate the existing universal commutative-ring identity at $X=x+\varepsilon$ in the dual numbers ($\varepsilon^2=0$), or to differentiate the displayed finite polynomial sums termwise after clearing denominators. Only $1-x$ needs to be a unit, since $(1-x)^2=x-3$ and $x(3-x)=4$.

Now $g(x)=\lambda$ exactly, $g'(x)=x(1+x)/(1-x)$, and $(1-x)^{p^2-1}=1\pmod p$ by Frobenius. The derivative of this last factor is $1/(1-x)$ modulo $p$. Every value to which these two factors are applied is divisible by $p$. Differentiate and evaluate to obtain
$$
4x Q'(\lambda)= 2d/(1-x)+g'(x)\big(Q'(\lambda)+D'(\lambda)\big).
$$
Thus
$$
\left(4x-2g'(x)\right)D'(\lambda)
= d\left(\frac2{1-x}+\frac{g'(x)-4x}{2\mu}\right)=0.
$$
The last equality follows from $4\mu/(1-x)+g'(x)-4x=4+x(1+x)/(1-x)=0$. The coefficient of $D'$ is $2x(1-3x)/(1-x)$, a unit because $(1-3x)(1-3(3-x))=28$. This proves $D'(\lambda)=0$ modulo $p^2$.

Finally finite Clausen gives $D(z)^2=E_N(-z(1-z))$. Since $D(\lambda)=0$ modulo $p$ and $D'(\lambda)=0$ modulo $p^2$, the derivative of the right side vanishes modulo $p^3$. Here $1-2\lambda$ is a unit because its square is $-63$ for $p>3$, $p\ne7$. Hence the weighted $E_N$ sum at $-16$ vanishes modulo $p^3$. Comparing it to the weighted cube sum costs only the correction factor $1-p^2\sum_{j=1}^t(2j-1)^{-2}$ for every lower half-block, and the weighted cube sums of individual blocks vanish modulo $p$. This proves the desired weighted vanishing.
