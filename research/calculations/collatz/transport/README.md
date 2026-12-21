# A decreasing rational test for bounded Collatz trajectories

At each ternary precision $k$, the [high-gain law](../asymptotics/README.md) gives a finite probability vector $p_k$. It describes the residue of a uniformly sampled target reached from a much smaller positive start, first taking the target cutoff to infinity and then letting the gain requirement grow. Here the same vector gives an exact criterion for whether **every ordinary Collatz orbit is bounded**.

Let $p_0(y)=1$. Extend $p_k$ periodically with period $3^k$. The equations
$$
4p_{k+1}(y)=p_{k+1}(2y)
 +3\mathbf 1_{y\equiv 2\pmod 3}\,p_k(\lfloor 2y/3\rfloor)
$$
uniquely determine the vector at each level. Indeed the difference of two solutions has maximum absolute entry at most one fourth of that same maximum. Each entry is rational. The Lean proof of the equations is `point_recursion` and rationality follows from `rational_law`.

Define, for positive integer $y$,
$$
S_k(y)=\frac{3^k p_k(y)}{y^2},\qquad
M_k=\max_{1\le y\le 3^k} S_k(y),\qquad
A_k=\frac{3}{3^k}+\sum_{\substack{1\le y<3^k\\y\text{ odd}}} S_k(y).
$$

Both $M_k$ and $A_k$ are finite rational expressions. The following statements are proved in [TernaryTransport.lean](./TernaryTransport.lean).

* $A_k$ is positive and nonincreasing. The limit exists.
* $M_k$ converges and $\sum_k|M_{k+1}-M_k|<\infty$.
* Every ordinary trajectory is bounded if and only if $A_k\to 0$, equivalently $M_k\to 0$. For either sequence it suffices to have arbitrarily small values.
* If the trajectory of $x$ is unbounded, every $M_k$ and $A_k$ is at least $e^{-2380/9}/x^2$.
* Unconditionally, $\sum_k S_k(y)<\infty$ for each fixed $y$. For **every** real weight $w(y)\to 0$, $w(y)S_k(y)$ tends uniformly to zero as $k\to\infty$. This follows from `weighted_uniform` by applying it to $|w|$.

The missing assertion is decay for weight $w=1$. A positive limiting mass could move to larger and larger integers while all fixed sites lose their mass. Boundedness would still leave the problem of ruling out other cycles. This work proves neither of those open assertions.

## Why the square weight occurs

Write $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. For an odd positive start $x$, let $x_i$ be the odd states along its $T$ trajectory in order, including repetitions and beginning with $x_0=x$. Each exists because repeated halving reaches an odd integer. Put
$$
r(z)=\left(\frac{3z}{3z+1}\right)^2,\qquad
C_k(x)=\frac1{x^2}\prod_{i<k} r(x_i).
$$
Assign zero credit to even starts. Write $x\to_k y$ if some prefix ending at $y$ has exactly $k$ odd departures. This permits the endpoint to follow the last odd departure by any number of subsequent halvings.

The main identity is `transport_identity`. For $k>0$ and $y>0$,
$$
S_k(y)=\sum_{x\to_k y} C_k(x).
$$
For odd $y$ this also holds at $k=0$, by `odd_transport`.

To see the mechanism, multiply the probability equation by $3^{k+1}/(4y^2)$. The first term becomes $S_{k+1}(2y)$. The second, when present, becomes $r(z)S_k(z)$ for $z=(2y-1)/3$. This is `score_recursion`. On the trajectory side, the same two incoming branches partition the contributing starts. They cannot overlap. A path reaching $y$ by an odd departure would already have made all $k+1$ odd departures at $y$, so it cannot then move up to $2y$ without an additional odd departure. See `arrivals_disjoint` and `totalAt_recursion`.

Induct on $k$. At each new level the difference $D$ between the two expressions satisfies $D(y)=D(2y)$. Both expressions vanish as $y\to\infty$ at fixed $k$. The probability side is bounded by $3^k/y^2$. For the trajectory side, a fixed seed $x$ reaches only $y\le 3^k(x+1)$ at level $k$, and the sum is dominated by $\sum_{x\ge1} x^{-2}$. Iterating doubling gives $D(y)=0$. No boundedness assumption on a whole orbit is used.

## From site weights to the decreasing test

Each seed reaches exactly one odd state at level $k$. Hence
$$
P_k:=\sum_{y\text{ odd}} S_k(y)=\sum_x C_k(x),
\qquad P_k-P_{k+1}=\sum_{y\text{ odd}}(1-r(y))S_k(y).
$$
The first equality uses nonnegative summable terms, justifying the change in summation order. The second shows that the total loss bounds the loss at any odd site. Since $1-r(y)>0$ there, summing in $k$ proves fixed-site summability. Even sites are controlled by removing factors of two. See `survival_identity`, `loss_identity` and `score_pointwise_sum`.

The maximum over all positive integers equals $M_k$ by periodicity of $p_k$. Passing to an odd representative through halving can only increase the score. The mass retained at a maximizing odd site is transferred onward, so $M_k-M_{k+1}\le P_k-P_{k+1}$. Thus both $P_k$ and $P_k-M_k$ are nonnegative and nonincreasing. This proves convergence and finite variation of $M_k$.

For $m\ge1$ the whole block $[m3^k,(m+1)3^k)$ contributes at most $1/(m^2 3^k)$ to $P_k$, since it contains each class once. Telescoping with $1/m^2\le 2/m-2/(m+1)$ yields
$$
P_k+3^{-k}\le A_k\le P_k+3\cdot 3^{-k}.
$$
Consequently $A_{k+1}\le P_{k+1}+3^{-k}\le A_k$, and $A_k$ has the same limit as $P_k$.

## What can survive in the limit

For a bounded trajectory each retained factor is at most $r(B)<1$ for some bound $B$ depending on the seed. Dominated convergence then forces $P_k\to0$ if every orbit is bounded.

An unbounded trajectory cannot repeat. If $t$ shortcut steps have $k$ odd departures, the exact remaining credit for an odd seed is
$$
C_k(x)=\left(\frac{2^t T^t(x)}{3^k}\right)^{-2}.
$$
The [uniform distortion bound](../LogLaw.lean) puts the denominator before squaring between $x$ and $x e^{1190/9}$. The corresponding lower bound for $M_k$ applies to even starting points too, via `orbit_projection`. The final statements `finalCredit_positive` and `certificate_mass_limit` identify
$$
\lim_k A_k=\sum_{x\ge1}\lim_k C_k(x),
$$
where a summand is positive precisely when $x$ is odd and its ordinary Collatz orbit is unbounded.

## Reproduction

With this tree under `research/calculations/collatz/transport/`, a prepared Frontier Lean environment in the same repository suffices. For a separate checkout set `FRONTIER_ROOT` to that checkout. The [replay script](./replay.py) imports only the local sources and the prepared Lean dependencies.

```sh
python3 replay.py
```

The script builds in an empty temporary directory with automatic implicit parameters disabled and warnings treated as errors. [AuditTransport.lean](./AuditTransport.lean) requests 40 axiom reports. [checked.txt](./checked.txt) records the fresh build, source hashes and axiom reports. This is a direct Lean verification of partial results. There is no Frontier verdict on the conjecture.

### Optional numerical check

The computational files are separate from the Lean proof. From this directory run

```sh
g++ -std=c++17 -O2 -Wall -Wextra -Werror enclose.cpp -o /tmp/collatz-enclose
/tmp/collatz-enclose 16 > /tmp/collatz-enclosures.csv
cmp /tmp/collatz-enclosures.csv enclosures.csv
python3 exact.py
```

The C++ program checks all $3^k$ equations at every level up to 16, using about 460 MB of memory at the last level. All recorded interval endpoints are integer numerators over $Q=2^{61}$. For integer approximations $b_k(y)$ let $R$ be the largest residual $b_k(2y)+3\mathbf1 b_{k-1}(z)-4b_k(y)$. The program checks that every residual is nonnegative. If $0\le Qp_{k-1}-b_{k-1}\le e_{k-1}$, taking the minimum and maximum of the error in the recurrence yields
$$
0\le Qp_k-b_k\le e_{k-1}+R/3.
$$
The code rounds this bound upward. A single score has numerator error at most $3^k e_k+1$ after rounding downward. The sum of scores has error at most $2\cdot3^k e_k+3^k$ using $\sum_{y\ge1} y^{-2}\le2$. The program separately checks that the odd maximizing site is separated from the runner-up, allowing the score error. The Python script independently solves the recurrence with exact fractions through $k=7$ and compares the results.

| $k$ | Maximizing odd site | $M_k$ approximately | $A_k$ approximately |
|---:|---:|---:|---:|
| 1 | 1 | 0.600000 | 1.600000 |
| 8 | 1 | 0.023351 | 0.033738 |
| 13 | 1 | 0.001918 | 0.009095 |
| 14 | 263 | 0.001615 | 0.008203 |
| 15 | 395 | 0.001611 | 0.007635 |
| 16 | 593 | 0.001608 | 0.007243 |

The shift from 1 to 263, 395 and 593 illustrates why fixed-site convergence alone cannot settle the limit. Those three integers form consecutive odd states of the orbit of 27. The numerical rows give no asymptotic conclusion.

The proofs, computational checks and notes were developed by OpenAI GPT-6 with Lean, Mathlib, the pinned FormalConjectures definitions, Python and C++/g++. The mathematical context and upstream definitions are documented in the adjacent research directories.
