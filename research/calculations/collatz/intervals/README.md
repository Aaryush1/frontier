# How many distinct Collatz states can lie in one interval?

Let $F$ be the ordinary Collatz map or its shortcut $T$, which performs the forced halving as part of each odd step. Set
$$
p=\frac{\log 2}{\log 3},\qquad
h=\frac{-p\log p-(1-p)\log(1-p)}{\log 2}\approx0.9499555272,
\qquad R=2^h.
$$
An absolute constant $C$ works for every starting value $x$, every interval location $M\ge0$ and every integer length $N\ge1$ in
$$
\#\big(\{F^i(x):i\ge0\}\cap[M,M+N)\big)
\le C\,\frac{N^h}{(1+\log N)^{3/2}}.
$$
Only distinct states count. The interval may be arbitrarily far from zero compared with its length. The estimate includes the transient portion of eventually periodic orbits. The main Lean theorems are [ordinary_interval and shortcut_interval](./TranslatedIntervals.lean) in namespace `CollatzVisits.Critical.Edge`.

A second estimate holds uniformly over **all centers** $z\in\mathbb N$. Write $\rho_y=\max(1,|y-z|)$. For each $a>1$ there is a finite $C_a$ such that for every finite set $S$ of distinct visited states,
$$
\sum_{y\in S}\frac{\sqrt{1+\log\rho_y}}
 {\rho_y^h(1+\log(1+\log\rho_y))^a}\le C_a.
$$
The tail with $\rho_y\ge D\ge1$ is bounded by $C_b/(1+\log(1+\log D))^{a-b}$ for every $1<b<a$. See [radial_uniform, radial_tail, ordinary_radial and shortcut_radial](./CriticalPotential.lean). In particular, a nonrepeating trajectory has a convergent infinite time series, including at center zero.

These improve the [earlier entropy estimate](../critical/README.md), which established summability at center zero with a numerator $(1+\log y)^s$ for $s<1/2$. The proofs below do not show that the exponent $h$ or the logarithmic power $3/2$ is optimal on actual trajectories. The constants are large. Neither convergence to one nor the exclusion of nontrivial cycles follows from the estimates.

## Proof guide

### From parity words to a walk

For a start $y$, let $Q_i$ be the number of odd inputs in the first $i$ shortcut steps and put $S_i=Q_i-pi$. As the start ranges over any complete residue system modulo $2^m$, its first $m$ parities run through all length-$m$ binary words exactly once. This follows by pairing the two dyadic lifts with opposite next letters.

Give an odd letter probability $p$, an even one probability $1-p$. The probability of a word of length $m$ is $R^{-m}e^{\theta S_m}$ where $\theta=\log(p/(1-p))\ge1/3$. Under this tilt each step is centered. Define
$$
d_j=16(j+1),\quad D_j=d_j+1,\quad
W(i)=D_{\lfloor\log_4 i\rfloor},\quad W(0)=D_0=17.
$$
Keep words satisfying both inequalities
$$
S_i\ge-W(i),\qquad S_i\ge-W(m-i)\qquad (0\le i\le m).
$$
Call their set $E_m$. The normalized count $R^{-m}\#E_m$ is the tilted expectation of $e^{-\theta S_m}$ restricted to these words. See `count_walk` in [BridgeBound.lean](./BridgeBound.lean). A restriction near each end and a point estimate in the middle supply three inverse square roots.

### One end, for either direction of the walk

[RecedingWall.lean](./RecedingWall.lean) works for any $1/3\le q\le 2/3$, with increments $1-q,-q$ of probabilities $q,1-q$. This covers $q=p$ and the reversed increments $q=1-p$.

First impose a constant lower barrier $-D$. From $s\ge-D$, write $u=s+D+1$. A step can lower $u$ by at most one. The potential $F(u)=1-e^{-\lambda u}$ thus remains nonnegative on the departure that crosses the barrier. Its expected one-step decrease is at least $\lambda^2 e^{-\lambda u}/108$ because
$$
(1-q)e^{\lambda q}+q e^{-\lambda(1-q)}\ge1+\lambda^2/108.
$$
Removing paths that crossed can only increase the decrease. If $P_n(s)$ denotes the probability of staying above the barrier through $n$ steps, induction gives
$$
nP_n(s)\le(108/\lambda^2+n)F(u).
$$
The potential decrease pays for the extra unit of time. At $n\ge B^2$ take $\lambda=1/B$ to get $BP_n(s)\le109u$. The first moment of $u$ on surviving paths is at most its initial value. See `flat_survival` and `flat_capital`.

Now require the lower barrier $-W(i)$ at step $i$. Start at $s\ge-17$. Denote the mass surviving through $4^j$ by $M_j$ and its unnormalized first moment of position plus $D_{j+1}+1$ by $H_j$. Throughout the next block we may relax the barrier to $-D_{j+1}$. Its length is at least $(2^j)^2$, so
$$
2^j M_{j+1}\le109 H_j,\qquad
H_{j+1}\le H_j+16M_{j+1}.
$$
Here $H_0\le s+34$. Since $1+1744/2^j\le e^{1744/2^j}$, the moments are bounded by $e^{3488}(s+34)$. In particular
$$
2^j M_j\le218e^{3488}(s+34).
$$
The moving barrier allows a summable charge for failed words while preserving the inverse square-root survival factor. This is `wing_survival`.

### The free middle and the reverse step

For an unrestricted centered walk $X_n$ with $X_0=s$, a one-step covariance identity gives
$$
\mathbb E[(X_{n+1}-s)f(X_{n+1})]
=(n+1)q(1-q)\mathbb E[f(X_n+1-q)-f(X_n-q)].
$$
Take $f$ to be the indicator of $[z+1-q,\infty)$. The difference on the right is nonnegative everywhere and equals one at $z$. The variance identity and $2B(X_{n+1}-s)f(X_{n+1})\le (X_{n+1}-s)^2+B^2$ give $\Pr(X_n=z)\le9/B$ for $n\ge B^2$. See `stein` and `point_bound`.

Choose $k=4^j$ and $n=m-2k\ge k$. Keep the left barrier for the first $k$ steps and the right barrier for the last $k$, dropping restrictions in the free middle. For each initial segment the middle distribution is dominated by $9/2^j$ times counting measure on a translated unit lattice.

The lemma `dual` in [BridgeBound.lean](./BridgeBound.lean) moves each suffix step from the terminal test onto the lattice weights. Reindex the downward and upward terms separately. At the two edges of the finite lattice add nonnegative terms. This leaves the walk with reversed increments, tested against $-W(i)$ from the endpoint. Thus its survival from endpoint $s\ge-17$ costs at most $218e^{3488}(s+34)/2^j$. The remaining sum of $(s+34)e^{-\theta s}$ over this part of any translated unit lattice is uniformly bounded by telescoping the function
$$
119e^{17\theta}e^{-\max(s+17,0)/6}.
$$
This is `reverse_sum`. Combining the two survival factors with the middle point estimate proves `sharp_bridge`, namely $R^{-m}\#E_m\le C_0/(2^j)^3$ when $3\cdot4^j\le m$. For $m\ge3$ take the largest such $j$. Then $m<12\cdot4^j$, giving a bound $O((m+8)^{-3/2})$. Small lengths are immediate.

### Charging failed words to smaller translated intervals

Consider any finite set $A$ of states on a single shortcut orbit, with all pairwise distances less than $2^m$. Distinct states in $A$ have distinct residues modulo $2^m$, so the number with admissible words is at most $\#E_m$. [SharpVisits.lean](./SharpVisits.lean) gives a direct recurrence for intervals starting at zero. The translated proof in [TranslatedIntervals.lean](./TranslatedIntervals.lean) needs additional control of the multiplicative factor.

For a failed word let $t$ be its first failure. Choose the violated wall, so $i=t$ or $i=m-t$, and take $j=\lfloor\log_4 i\rfloor$ with the same convention at zero. Consecutive wall levels differ by at most 16, and one step lowers $S$ by at most one. Hence
$$
-D_j-17\le Q_t-pt<-D_j.
$$
The integer $Q_t$ therefore has at most 18 possible labels, including one spare. Group starts by the side, $j$, $i$ and label. Within one group $Q_t=u$ is fixed and
$$
3^u 2^{d_j+9}\le 3^{u+d_j+1}<2^t.
$$
The first inequality uses $2^{25}\le3^{17}$ and $d_j\ge16$. For any two starts $y,w$ of that group, the affine bounds on the shortcut map give
$$
2^t(T^t y-T^t w)\le3^u(y-w+2^t)<3^u2^{m+1}.
$$
Their images have pairwise distances below $2^{m-d_j-8}$, independently of the location of the original interval. This is `image_close`. Shifting any finite subset of one orbit by $t$ steps loses at most $t$ distinct values by [path_loss](../Sparse.lean), even in the presence of a cycle.

Use the normalized count $w_m\#A$ where $w_m=(m+8)^{3/2}/R^m$. At most $4^{j+1}$ distances $i$ correspond to one level. For $d_j+8\le m$, the estimate `local_lag` gives
$$
4^{j+1}w_m\le \frac{(1/9)^{j+1}}6 w_{m-d_j-8}.
$$
Every nonempty group has positive smaller scale. Summing over both sides, all 18 labels and the levels costs at most $(36/6)\sum_{j\ge0}9^{-(j+1)}=3/4$ of the inductive bound. The polynomial errors are bounded because $w_m(m+1)^3\le16^5$. Strong induction proves `local_net`.

Every ordinary state is either a shortcut state $y$ or an extra state $3y+1$. Pulling the latter back to $y$ preserves the interval diameter bound. This accounts for a factor of two. Taking $m=1+\lfloor\log_2 N\rfloor$ proves the advertised estimate. The Lean expression for its constant is `intervalPrice`.

### The centered potential

Group states by $n=\lfloor\log_2\rho_y\rfloor$ and then by $j=\lfloor\log_2(n+1)\rfloor$. A shell lies in an interval of length $2^{n+2}$. Its pointwise visit estimate gives a total cost bounded by
$$
\frac{C'_a}{2^j(j+1)^a}.
$$
Indeed $1+\log\rho_y\le n+10$ and $1+\log(1+\log\rho_y)\ge(j+1)/4$. The square-root numerator consumes one half power of the logarithm, leaving one inverse power. The $j$-th group contains fewer than $2^{j+1}$ shells, so the $a$-series converges. See [CriticalPotential.lean](./CriticalPotential.lean). The tail follows by applying the bound at $b$ and extracting a power $a-b$ of the smallest denominator.

## Reproduction

With the prepared Frontier Lean environment, run `python3 replay.py`. For a separate checkout set `FRONTIER_ROOT` to that checkout. The script uses the six local core modules and [CriticalEntropy.lean](../critical/CriticalEntropy.lean), builds all files in a fresh temporary directory and treats warnings as errors. [AuditIntervals.lean](./AuditIntervals.lean) requests 52 dependency reports. [checked.txt](./checked.txt) records the source digests and results. This is direct Lean verification of partial results. No Frontier checker verdict on the conjecture is claimed.

OpenAI GPT-6 developed the proofs and explanation with Lean, Mathlib, the pinned FormalConjectures definitions and Python.
