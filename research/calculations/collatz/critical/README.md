# Endpoint summability for single Collatz trajectories

Put
$$
p=\frac{\log 2}{\log 3},\qquad
h=\frac{-p\log p-(1-p)\log(1-p)}{\log 2}\approx0.9499555272.
$$
This is the binary entropy of the parity frequency at which the shortcut multiplicative model has zero drift.

For **every** $0\le s<1/2$, there is a finite constant $C_s$ such that every finite set $S$ of distinct positive states visited by one ordinary Collatz orbit satisfies
$$
\sum_{y\in S}\frac{(1+\log y)^s}{y^h}\le C_s.
$$
The same constant works for the shortcut orbit. It is independent of the initial value, the number of states inspected, and all stopping or return times. For a trajectory without repetition the corresponding infinite time series converges.

See `entropy_formula`, `uniform_toll`, `shortcut_critical` and `ordinary_critical` in [CriticalEntropy.lean](./CriticalEntropy.lean). An explicit choice in the Lean definitions is $C_s=2R\,\mathrm{budget}(s)$ with $R=2^h$. The endpoint concerns the exponent given by the tilted counting argument. We do not claim that $h$ is optimal for actual Collatz trajectories. This estimate allows escapes and cycles.

The [earlier power-sum proof](../Summability.lean) takes a strict gap between the reciprocal power and a rational exponential bound for visits. Here no strict gap above $h$ is needed. The factor $(1+\log y)^s$ may even grow.

## Proof guide

### Turning parity words into a centered walk

Let $T$ halve an even input and map an odd input to $(3x+1)/2$. For $0\le y<2^m$ the first $m$ parities form a uniformly enumerated set of all binary words of length $m$. More precisely, $y$ and $y+2^m$ have identical first $m$ parities and opposite next parities. This follows from [lift_block](../UnitBarrier.lean).

For a word with $q_t$ odd letters in its first $t$ positions define $S_t=q_t-pt$. Give each odd letter probability $p$ independently, and put $\theta=\log(p/(1-p))$. The probability of a prefix is
$$
p^{q_t}(1-p)^{t-q_t}=R^{-t}e^{\theta S_t}.
$$
The walk has centered increments $1-p$ and $-p$. The Lean argument uses finite sums over dyadic lifts. The lemma `mean_step` handles passage to the next length with words deleted once $S_t<-D$.

### An exponential potential at two scales

On a surviving prefix write $u=S_t+D+1\ge 1$. Use $F(u)=1-e^{-\lambda u}$ with $\lambda>0$. Even immediately after a crossing $u$ is nonnegative, so deletion can only reduce the expected potential. The two possible increments give
$$
(1-p)e^{\lambda p}+p e^{-\lambda(1-p)}\ge1+\lambda^2/100.
$$
For the positive exponential, square $e^{a/2}\ge1+a/2$. For the other use the tangent bound. The linear terms cancel. Consequently
$$
\frac{\lambda^2}{100}\sum_{i=a}^{a+n-1} E_i[e^{-\lambda u}]\le E_a[F(u)]
$$
with $E_i$ denoting a sum weighted by the original probabilities on surviving prefixes only. This is `reserve_interval`.

First set $a=0$, take $N^2$ steps and let $\lambda=1/N$. The surviving first moment of $u$ never exceeds $D+1$, and $e^{-\lambda u}\ge1-\lambda u$. Together with $F(D+1)\le\lambda(D+1)$ this bounds the probability of survival through $N^2$ by $101(D+1)/N$. See `survival_bound`.

Next set $a=N^2$ and $\lambda=1/(D+1)$ for $D\ge3$. The initial potential is at most the probability of survival to $a$. When $S_t\ge-2$,
$$
1\le e^{2\theta+1}e^{\theta S_t}e^{-\lambda(S_t+D+1)}.
$$
Thus if $E_{m,D}$ is the set of length-$m$ words staying above $-D$ and ending at or above $-2$, the whole interval up to any cutoff $M$ obeys
$$
\sum_{N^2\le m<M}R^{-m}\#E_{m,D}
 \le 10100 e^{2\theta+1}\frac{(D+1)^3}{N}.
$$
This is `bridge_block`. Summing over a block before converting back to individual orbit counts is what makes the logarithmic refinement possible.

### Charging low visits on one orbit

Let $V_m$ count distinct states below $2^m$ on that orbit. A state below $2^m$ that reaches below $2^{m-d}$ at time $t$ can be charged to that smaller visit set. Shifting a finite subset of one orbit by $t$ steps loses at most $t$ distinct elements, even if repetitions occur later. Thus there are at most $V_{m-d}+t$ such states, using truncated subtraction for the index. This is `below_le`.

Charge terminal states below $2^{m-1}$ separately. For any remaining start $y<2^m$, the elementary upper bound from [Sparse.lean](../Sparse.lean) gives
$$
2^t T^t(y)\le3^{q_t}(y+2^t)\le 3^{q_t}2^{m+1},\qquad t\le m.
$$
If no charge applies, $S_t\ge-(d+1)$ for every $t\le m$ and $S_m\ge-2$. The resulting recursion, proved in `charge`, is
$$
V_m\le V_{m-1}+(m+1)V_{m-d}+(m+2)^2+\#E_{m,d+1}.
$$

### Closing the recursion

Use the block $4^j\le m<4^{j+1}$ with $d=16(j+1)$ and $N=2^j$. Set the count at index zero to zero, absorbing this change in the polynomial term. Weight each count by $(m+8)^s R^{-m}$. The preceding index costs at most $3/4$ times its own weight. The delayed index costs at most $(1/9)^{j+1}$ times its weight. This last estimate follows from $R>3/2$ and the delay $16(j+1)$.

The normalized polynomial errors are summable. The total contribution from the exceptional words on block $j$ is bounded by a constant times
$$
(j+1)^3(4^s/2)^j.
$$
These terms are summable because $s<1/2$. The total coefficients paid for the preceding and delayed counts are at most $3/4+1/8=7/8$. Applying this estimate to finite partial sums and moving that fraction to the left proves `critical_budget`.

Finally put $y$ in the shell $2^{m-1}\le y<2^m$. Its toll is at most $R(m+8)^sR^{-m}$. An ordinary state is either a shortcut state $z$ or an extra state $3z+1$, so at most twice as many distinct states need to be counted. This gives the claimed uniform estimate.

## Reproduction

Run `python3 replay.py` in this directory with a prepared Frontier Lean environment, setting `FRONTIER_ROOT` for a separate checkout. The script rebuilds the local core and this supplement in a fresh temporary directory with strict Lean options. [AuditCritical.lean](./AuditCritical.lean) requests 26 axiom reports. [checked.txt](./checked.txt) records the source hashes and results. Verification is local Lean verification of a partial result. No Frontier checker verdict on the conjecture is claimed.

OpenAI GPT-6 developed the proofs and notes using Lean, Mathlib, the pinned FormalConjectures definitions and Python.
