# The fourth power modulus in A079727 conjecture 3

**The complete proof passed Frontier’s checker.** This informal note describes an earlier version of the argument. See the [Lean source](../../attempts/oeisa79727.conjecture3/20261219-aaryush1-83ff9b/solution.lean) and [verdict](../../checks/83ff9b.json). The final proof uses reflection at a negative block instead of computing the harmonic sum in the boundary term.

Write $p>3$ for a prime congruent to $3,5,6$ modulo $7$, $m=(p-1)/2$, $N=(p^2-1)/2=mp+m$. The case $p=3$ is a direct calculation. Set $C_i=\binom{2i}{i}$ and $A_i=C_i^3$. Denote the partial sums of $A_i,iA_i,i^2A_i$ through index $b$ by $G_b,H_b,K_b$.

## A rectangular summation

Put $W(i,j)=i^2-ij+j^2$. Sum the recurrence $(i+1)^3 A_{i+1}=8(2i+1)^3 A_i$ and its version for $j$ over $0\le i\le m$, $0\le j\le N$. Use the weight $1/(i+j)$ on the unshifted left hand terms, defining it to be zero at $(0,0)$. Since $(i+j)W(i,j)=i^3+j^3$, the result after shifting is

$$
\begin{aligned}
 &(63K_m+32H_m+16G_m)G_N +(32G_m-63H_m)H_N+63G_m K_N\\
 &=8p^3 A_m\sum_{j=0}^N\frac{A_j}{m+j+1}
   +8p^6 A_N\sum_{i=0}^m\frac{A_i}{N+i+1}.
\end{aligned}
$$

This is an exact rational identity. The coefficient on each $A_iA_j$ on the left is $16W(2i+1,2j+1)-W(i,j)$. For Lean one may multiply throughout by $p$, work modulo $p^5$, and substitute any values $r(s)$ satisfying $s r(s)=p$ for $1\le s\le m+N+1<p^2$. All denominators have at most one factor $p$.

## The single surviving boundary

The second boundary is zero modulo $p^4$. In the first boundary the terms $j=pt+i$ with $i\ne m$ contribute zero in aggregate modulo $p^4$. Indeed terms with $i>m$ have a carry, and for fixed $i<m$ the sum over $0\le t\le m$ reduces modulo $p$ by Lucas to a multiple of $G_m$, zero by conjecture 4.

For $j=pt+m$ use $C_{pt+m}=\binom{(2t+1)p-1}{pt+m}$. Splitting the product at multiples of $p$ gives
$$
C_{pt+m}\equiv (-1)^m C_t (1-(2t+1)p L_m)\pmod{p^2},
\qquad L_m=\sum_{i=1}^{m}1/i .
$$
The factors at multiples of $p$ give $C_t$ and every complete block of nonzero residues has reciprocal sum zero modulo $p$. Consequently
$$
A_m A_{pt+m}\equiv A_t(1-6p(t+1)L_m) \pmod{p^2}.
$$
After dividing by $t+1$ and summing, the correction disappears since $G_m$ vanishes modulo $p$. Finally
$$
8\sum_{t=0}^m A_t/(t+1)\equiv 63 K_m+32H_m+16G_m\pmod{p^2}.
$$
This follows by summing $(t+1)^2 A_{t+1}=8 A_t(8t^2+4t+2-1/(t+1))$. The last term has a factor $p^3$.

## Finishing the deduction

The lower-modulus arguments give $p^2\mid G_m$, $p\mid H_m$ and $p\nmid K_m$. The second moment $K_N$ vanishes modulo $p^2$ by the normalized blocks of conjecture 4. In detail, the sum of the second moments of a normalized block is affine in $t$ with slope a multiple of $p$. Its block multiplier $A_{pt}$ equals $A_t$ modulo $p^2$ by the same splitting into complete blocks. Summing gives zero by the first two divisibilities.

It remains to show $p^3\mid H_N$. The accompanying weighted-sum argument uses the finite Clausen and Landen identities. The two Wronskian evaluations there can be replaced by the fact that $f(z)-4(-1)^m J(1-z)$ is a constant multiple of $P(z)$ modulo $p$. Both terms satisfy the same inhomogeneous Legendre differential equation. A homogeneous solution of degree at most $m$ is fixed by its constant coefficient. Thus $f(\lambda)=4(-1)^m J(\mu)$ at the root $P(\lambda)=0$, which suffices for the ratio between the derivative difference and the value. No separate evaluation of that value is needed.

With these bounds the rectangular identity gives
$$
(63K_m+32H_m+16G_m)(G_N-p^2)\equiv0\pmod{p^4}.
$$
The first factor is a unit as $p\notin\{3,7\}$, proving the desired congruence.
