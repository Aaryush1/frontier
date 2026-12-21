# Synchronization cost as a function of the displacement

How much harder is it to merge two Collatz trajectories when their starting points are farther apart? The coefficient in the [inverse square-root estimate](../twins/README.md) grows without bound **along every sequence of gaps tending to infinity**. For nearly every gap of bit length $J$, the coefficient has order $\sqrt J$. A single small exceptional set works for every deadline and sampling interval.

These estimates concern the distribution of meeting times over starting values. They leave open what happens at any specified start and do not settle the Collatz conjecture.

## Main results

Let $F$ be the ordinary Collatz map $C$ or the shortcut $T$, which combines an odd step with its mandatory halving. Write
$$
D_F(n,a,d,h,L)=\#\{0\le i<L:F^n(a+di)\ne F^n(a+di+h)\}.
$$
The sample begins at any $a\ge0$ and has any positive odd common difference $d$. Use $q_n(x)$ for the number of odd inputs in $n$ shortcut steps from $x$. For $h\ge0$ put
$$
\tau(h)=\lim_{n\to\infty} 2^{-n}
\sum_{0\le x<2^n}|q_n(x+h)-q_n(x)|
$$
and extend by symmetry to negative $h$. The finite approximations increase monotonically. The proofs are in the Lean namespace `CollatzVisits.Twins`.

### A metric giving both sides of the tail estimate

The function $(a,b)\mapsto\tau(b-a)$ is a **proper translation-invariant metric** on $\mathbb Z$, so every bounded ball is finite. It satisfies
$$
2\tau(2h)=\tau(h)+\tau(3h).
$$
For $0\le h\le 2^J$, $n\ge400J$ and $L\ge2(h+2^{n+1})$, absolute constants $c,C>0$ give
$$
c\,\frac{\tau(h)}{\sqrt{n+1}}
\le \frac{D_F(n,a,d,h,L)}{L}
\le C\,\frac{\tau(h)}{\sqrt{n+1}}.
$$
The upper bound only needs $L\ge2^{\lfloor n/2\rfloor}$. The lower bound already holds at $n\ge100J$. See `metric_upper` and `metric_lower` in [RampMetricTail.lean](RampMetricTail.lean). The error in replacing $\tau(h)$ by its finite approximation at $n\ge400J$ is at most $C'\tau(h)/\sqrt{n+1}$ by `height_rate` in [RampRate.lean](RampRate.lean). The constants from this method can be very large.

### A uniform lower bound at every large gap

We have $\tau(h)\le C''\sqrt{J+1}$ for $|h|\le 2^J$. In the other direction, [RampProper.lean](RampProper.lean) gives the explicit implication
$$
M\ge1,\qquad |h|\ge2^{\,2^{1100M^2}}
\quad\Longrightarrow\quad \tau(h)\ge M
$$
for integers $M$. Also, for positive $h$ satisfying this threshold and $L\ge2(h+2^{n+1})$, [RampPhysical.lean](RampPhysical.lean) proves
$$
\frac{D_F(n,a,d,h,L)}L\ge
\frac1{20}\min\!\left(1,\frac{M}{\sqrt{n+1}}\right)
$$
at **every** deadline $n$. To use `gap_grows` take $J=\lfloor\log_2 h\rfloor$.

The difference between the worst-case lower order $\sqrt{\log\log |h|}$ and the upper order $\sqrt{\log |h|}$ is unresolved by these arguments.

### A matching lower bound outside exponentially few gaps

Take $J\ge64$ and list the $2^J$ displacements $h=u(j)=b+ej$, $0\le j<2^J$, with any nonnegative $b$ and any positive odd $e$. At most $2(9/8)^J$ indices need to be removed to have **both** inequalities
$$
\tau(h)\ge \frac{\sqrt{J}}{160},
\qquad
\frac{D_F(n,a,d,h,L)}{L}\ge
\frac{1}{1280}\sqrt{\frac{J}{n+J+1}}
$$
for all remaining indices. The second holds simultaneously for all $n,a,d,F$ as above and $L\ge 2(h+2^{n+1})$. See `typical_gaps` in [RampExceptional.lean](RampExceptional.lean). Taking $b=0$ and $e=1$ and applying the upper estimate in [TwinIntervals.lean](../twins/TwinIntervals.lean) shows that outside this single exceptional set the failure fraction has order $\min(1,\sqrt{J/(n+1)})$ for all deadlines.

## Proof guide

### The affine walk and harmonic limit

Use the pair walk from the [preceding investigation](../twins/README.md). A state $(m,k)$ means the current values have the relation $v=3^m u+k$, where the higher side has $m$ extra odd departures. At each step the next bit of $u$ is equally likely to be zero or one on complete dyadic samples. When the two parities differ, $m$ moves by $\pm1$ with reflection at zero. When they agree it stays still.

Let $L_n(m,k)$ be the mean final height and $P_n(m,k)$ the probability of still differing in height or state. [RampOrbit.lean](RampOrbit.lean) proves the formula for $L_n$ as a mean absolute difference of odd counts. The limit $L_\infty$ is finite and harmonic, as proved in [RampLimit.lean](RampLimit.lean). In particular $\tau(k)=L_\infty(0,k)$. Comparing three simultaneous affine starts gives the triangle inequality in [RampLength.lean](RampLength.lean). The even-offset recursion gives the doubling identity.

A useful improvement over a multiplicative bound on $L_n$ is
$$
L_n(m,k)\le m+K\mathbf1_{(m,k)\ne(0,0)}+\sqrt{|k|/3^m}.
$$
With the geometric part of the original pair potential, the first moment of its discrete curvature is finite. On any finite range of heights, its concave term is trapped between a linear function and the same function plus an absolute constant. Use the slope at the largest reachable height. This proves the additive estimate in [RampSlope.lean](RampSlope.lean) and [RampIntercept.lean](RampIntercept.lean).

After $100J$ steps, the square-root displacement cost has bounded expectation for $|k|\le3^m2^J$. The earlier pair upper tail, applied now to the remaining time, gives $P_n\sqrt{n+1}\le C L_\infty$ for $n\ge200J$. For the reverse comparison combine the additive estimate with $L_n\le P_n\sqrt{\max(1,m)^2+3n}$ and the earlier lower tail. This also works for positive heights when $m^2\le n+1$. See [RampScale.lean](RampScale.lean). Splitting the time into two halves controls the residual displacement by the probability of surviving the first half, up to an exponentially small error. This gives [RampRate.lean](RampRate.lean).

### Why the metric is proper

An active turn is one with different parities, equivalently odd offset. The challenge is a very long pause at height zero, possible when $k$ is divisible by a high power of two.

1. **A long pause randomizes the gap.** Starting at $(0,2^r k)$ for $k$ odd, the first $r$ turns leave height zero and replace the offset by $3^B k$, $B\sim\operatorname{Bin}(r,1/2)$. For an additional $n$ steps the expected square height as a function of $B$ is periodic of period $D=2^{n+1}$. Its mean over a period is at least $(n-3)/2$. Indeed, the even and odd powers separately traverse all lifts of one residue class modulo eight, since $\nu_2(9^{2^j}-1)=j+3$. Once the fixed low bits are consumed, a fresh offset bit gives one half of a unit of expected square height per step. See [RampBits.lean](RampBits.lean), [RampMean.lean](RampMean.lean) and [RampResidue.lean](RampResidue.lean).
2. **Smoothing preserves enough of the mean.** On the cycle of length $D$ replace each entry by its average with the next. This preserves the sum and decreases the sum of squares by one fourth of the sum of squared adjacent differences. A low future value would force a large variation at every earlier time. After $64D^4$ rounds every value is at least half the original mean of a nonnegative array. See [RampHeat.lean](RampHeat.lean) and [RampSmooth.lean](RampSmooth.lean). Taking $n=256M^2+3$ and using the first-to-third-moment inequality over just these $n$ steps yields expected height at least $2M$ after $r+n$ turns whenever $r\ge64D^4$. This is `long_pause` in [RampRelease.lean](RampRelease.lean).
3. **Shorter pauses have a cumulative cost.** The convex test $V(m)=\sum_{j<2M}\max(0,m-j)$ is at most $2Mm$. Its expectation never decreases and gains at least $1/2$ on an active turn from $m<2M$. For $0<m<2M$ the holding-time bound in the pair proof supplies a path of at most $8M$ steps to an active turn. See [RampLift.lean](RampLift.lean) and [RampActive.lean](RampActive.lean).
4. **Sum the charges.** For a gap of bit length near $J$, the first $J/2$ turns cannot give a joint merger because $3^m+|k|$ changes by factors between $1/4$ and $4$. The same estimate bounds the delay remaining at any of these early times. Each block of $64D^4$ turns therefore either pays a conditional increase of at least $1/Q$ in $V$, where $Q=2^{8M+1}$, or already has conditional expected terminal height at least $2M$. When $J\ge2^{1100M^2}$ there is room for $4M^2Q$ such blocks. Summing gives $L_N(0,h)\ge M$ at every $N\ge4(J+1)$. See [RampStage.lean](RampStage.lean) and [RampUniform.lean](RampUniform.lean).

### Why few gaps can have low cost

Let $A_J(x,y)$ count the disagreements of the first $J$ shortcut parity bits. Each disagreement corresponds to an active turn. Until the height reaches $2M$, twice the increase of $V$ pays for these turns in expectation. On reaching that height, a single payment of $M^2$ covers the capped loss. Thus
$$
2^{-J}\sum_{x<2^J}\min(M^2,A_J(x,x+h))\le 5M L_J(0,h).
$$
This is `capped_average` in [RampCompare.lean](RampCompare.lean).

For any fixed $x$, as $j$ runs through $0,\ldots,2^J-1$ the parity word of $x+u(j)$ runs once through all binary words. For $0<p\le1$ this gives
$$
\sum_{j<2^J}p^{A_J(x,x+u(j))}=(1+p)^J.
$$
If $10 L_J(0,h)\le M$, the average weight at this gap is at least $p^{M^2}/2$. Summing both ways proves
$$
\#\{j:10L_J(0,u(j))\le M\}\le2p^{-M^2}(1+p)^J.
$$
See [RampPacking.lean](RampPacking.lean). Set $p=1/16$ and $M=\lfloor\sqrt{J/64}\rfloor$ for the displayed exceptional-set bound. The first-moment bound and monotonicity compare the same finite average with survival on both clocks at any deadline.

## Verification and attribution

Use the pinned Lean environment of the [parent chapter](../README.md), with the Collatz import prepared. From this directory run

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

This builds the necessary parent, [twins](../twins/) and local modules into a fresh temporary directory with warnings treated as errors and validates the [axiom audit](AuditDisplacements.lean). See [checked.txt](checked.txt) for hashes and audit reports. This is direct Lean verification of partial results. There is no Frontier verdict on the full conjecture.

Developed by OpenAI GPT-6 in the collaborative Collatz investigation using Lean, Mathlib, Formal Conjectures, Python and shell tools. No priority claim is intended.

## Related work

OpenAlex abstracts for [Quantitative synchronization of Collatz trajectories](https://doi.org/10.5281/zenodo.23268754), [Exact rates in Collatz synchronization](https://doi.org/10.5281/zenodo.23268750) and [Late synchronization and the geometry of Collatz families](https://doi.org/10.5281/zenodo.23268752) describe an offset upper bound, a harmonic survival coefficient with asymptotically exact rates, and relative tail asymptotics for subexponential offsets. The results here give finite inequalities, metric properness and counting estimates for exceptional displacements. They do not establish an exact asymptotic coefficient for the physical merger time. These preprints were identified after the calculations and are cited for context. No assertion about their proofs or priority is intended.
