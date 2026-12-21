# Boundedness from a single dyadic shell statistic

At precision $k$, take the rational ternary probabilities $p_k$ from the [transport calculation](../transport/README.md). Assign each positive integer $y$ the lower endpoint $2^m$ of its dyadic shell $[2^m,2^{m+1})$. Define the finite rational statistic

$$
B_k=3^k\sum_{\substack{1\le y<3^k\\ y\text{ odd}}}
      \frac{p_k(y)}{4^{\lfloor \log_2 y\rfloor}}.
$$

The following conditions are equivalent in [DyadicShells.lean](./DyadicShells.lean).

1. Every ordinary Collatz trajectory is bounded.
2. $B_k$ has a real limit. No candidate value is required.
3. For every $\varepsilon>0$ there are arbitrarily late, arbitrarily long stretches in which each downward step of $B_k$ is less than $\varepsilon$.
4. The mean absolute change
   $$\frac1N\sum_{k=0}^{N-1}|B_{k+1}-B_k|$$
   has lower limit zero.

5. Arbitrarily narrow bands capture a fixed positive fraction of the values in arbitrarily long windows.

In the bounded case $B_k\to0$. If even one trajectory is unbounded, a drop of at least some fixed $\varepsilon>0$ occurs in **every sufficiently late interval of some fixed length**. In particular the mean absolute change is eventually bounded below by a positive constant. The theorems give an oscillation criterion. They do not establish the criterion or eliminate nontrivial cycles.

## Proof guide

Write $S_k(y)=3^k p_k(y)/y^2$ and $d(y)=(y/2^{\lfloor\log_2 y\rfloor})^2$. For positive $y$ we have $1\le d(y)<4$. Let $P_k$ be the total odd mass from [TernaryTransport.lean](../transport/TernaryTransport.lean). The infinite extension $H_k$ of the finite sum $B_k$ satisfies
$$
0\le H_k-B_k\le 8\cdot 3^{-k},\qquad
H_k\le 4P_k\le 4P_0.
$$
See `shell_gap` and `shellMass_bound`.

For each odd seed $x$, write $x_k$ for its $k$-th odd state beginning with $x_0=x$, and $C_k(x)$ for its transported credit. The contribution to $H_k$ is $W_k(x)=d(x_k)C_k(x)$. If $x_k$ occurs after $t$ shortcut steps, the expression for the credit gives

$$
W_k(x)=\frac{9^k}{4^{t+\lfloor\log_2 x_k\rfloor}}.
$$

This cancellation is the reason for the dyadic denominator. Even seeds have zero contribution. The sum over all seeds is $H_k$ by `shell_decompose`.

Suppose some trajectory is unbounded. There is an odd seed $x$ with $W_k(x)\ge c>0$ at every level, by `enduring_shell`. Choose nonnegative integers $p,q$ with $q>0$ so that
$$
1<a=\frac{9^q}{4^p}<1+\frac{c}{4(4P_0+1)}.
$$
This uses irrationality of $\log 3/\log 2$ via `gainStep_small`.

For every odd seed $u$, the ratio $W_{k+q}(u)/W_k(u)$ is $a$ times an integral power of four. It is strictly less than four because credits are nonincreasing and $1\le d<4$. Thus either the ratio is exactly $a$ or it is at most $a/4$. This is `shellGap_split`.

Starting at **any** level, the first option cannot persist indefinitely for the chosen seed $x$. Take $L$ large enough that $a^L c>4P_0$. Among the next $L$ jumps of length $q$, one must use the second option. At that jump, beginning at level $j$, the chosen seed contributes at least $3c/4$ to $a H_j-H_{j+q}$. All other contributions to that difference are nonnegative. Our choice of $a$ gives $(a-1)H_j<c/4$. Therefore
$$
H_j-H_{j+q}\ge c/2.
$$

For sufficiently large $j$ the finite sum drops by at least $c/4$ over that same jump. At least one of its $q$ individual steps then drops by $c/(4q)$ or more. This proves `frequent_drops`. Summing over disjoint intervals proves `variation_gap`.

In the bounded case the infinite total mass tends to zero by dominated convergence. The finite sum follows, and its mean absolute changes vanish by Cesàro averaging.

## Uniform anti-concentration under escape

The strongest result here is `anti_concentration`. If even one trajectory is unbounded, then for every $\delta>0$ there exist a width $t>0$ and a length $N$ such that

$$
\#\{0\le i<n : b\le B_{j+i}<b+t\}<\delta n
$$

for **all** $n\ge N$, all starting indices $j\ge0$ and all real band positions $b$. Equivalently, if arbitrarily narrow bands capture a fixed positive fraction of the values in arbitrarily long windows, all trajectories are bounded. Neither the band position nor the starting index needs to be fixed. See `bounded_iff_dense_band`. A convergent subsequence indexed by a set with positive upper Banach density would in particular suffice, by `bounded_of_dense_limit`.

### Why one persistent seed forces dispersion

Use the infinite sum $H_k$ and the seed contribution $W_k(x)$ above. For a small $\eta>0$ put
$$
V_\eta(w)=\eta w+\min(w,\eta),\qquad
Z_k=\sum_x V_\eta(W_k(x)).
$$
Since $W_k(x)\le 4/x^2$ for every positive seed, dominated convergence lets us make $Z_k$ uniformly small by choosing $\eta$ small. This is `cutMass_small`.

Suppose $H_k\ge c>0$ due to one persistent seed. Fix a desired error $\rho>0$, and choose $\eta$ so that $Z_k<\rho c/2$ for every $k$. As before choose $a=9^q/4^p>1$ close to one, now taking $s=(a-1)c/2\le\eta^2/2$.

For a jump $w=W_k(x)$ to $z=W_{k+q}(x)$ define the losses
$$
D=aw-z,\qquad E=aV_\eta(w)-V_\eta(z).
$$
Both are nonnegative. When $w\le\eta$ we have $E\ge D$. If $w>\eta$ and the jump has a positive loss then $4z\le aw$, hence $E\ge\eta D\ge 3\eta^2/4$. Thus, whenever total $D$ is at least $s$, total $E$ is at least $s$. This is `cut_loss`.

If $H_{k+q}-H_k\le s$, then $aH_k-H_{k+q}\ge (a-1)c-s=s$. The transfer of loss and $(a-1)Z_k<\rho s$ give
$$
\mathbf 1_{H_{k+q}-H_k\le s}\le \rho+Z_k/s-Z_{k+q}/s.
$$
To count visits to $[b,b+s)$, add the difference of the two indicators of $H<b+s$ at indices $k$ and $k+q$. Indeed a visit followed by a rise larger than $s$ exits the band through the top. A later return from above has already been charged as a failure to rise. This is `band_price`.

Summation over a window telescopes both differences, leaving at most $\rho n$ plus a constant independent of the window and $b$. Passing from $H_k$ to $B_k$ uses the uniform tail $8\cdot3^{-k}$, width $s/2$ and a fixed allowance for the initial indices. Taking $\rho=\delta/2$ proves the stated estimate.

## Reproduction

With a prepared Frontier Lean environment, run

```sh
python3 replay.py
```

For a separate checkout, set `FRONTIER_ROOT` to its path. The script rebuilds in a fresh temporary directory with strict Lean options and checks [30 axiom reports](./AuditShells.lean). [checked.txt](./checked.txt) records the source hashes and reports. This is direct Lean verification of partial results, with no Frontier verdict on the conjecture.

The proofs and notes were developed by OpenAI GPT-6 using Lean, Mathlib and the pinned FormalConjectures definitions. Python runs the replay script.
