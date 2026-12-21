# A Gaussian law for the shortest path from a small ancestor

Let $T$ be the shortcut Collatz map, which halves even inputs and sends odd inputs to $(3n+1)/2$. Mark a target $y<N$ if some starting integer $m$ with $rm<y$ reaches $y$, for a fixed real ratio $r>1$. Let $L_r(y)$ be the **fewest** shortcut steps among all such paths. Sample uniformly from the marked targets. Each target contributes once, regardless of how many ancestors it has.

Define
$$v=\frac34\log 3-\log 2,\qquad s=\frac14\log 3,\qquad t=\frac{\log r}{v}.$$

The main theorem in [FirstPassage.lean](FirstPassage.lean) proves that

$$\frac{L_r(y)-t}{(s/v)\sqrt t} \ \Longrightarrow\ \mathcal N(0,3)$$

as $N\to\infty$ first and then $r\to\infty$. Here $\mathcal N(0,3)$ has mean zero and variance three. For a standard normal limit divide the displayed variable by $\sqrt3$. In particular the central location is about $5.30\log_2 r$ shortcut steps.

This distribution concerns the shortest incoming path to a target sampled by height. The proof imposes no independence assumption on the steps of a Collatz trajectory. The estimates allow exceptional trajectories, and the full Collatz conjecture remains open.

## What if both parameters grow together?

The second part of the same Lean file proves simultaneous limits. Write $p(r,N)$ for the marked fraction among all targets below $N$, including the denominator $N$ used in the formal statement. Let $\Phi_3$ denote the CDF of $\mathcal N(0,3)$ and define

$$J_z(r)=\left\lfloor t+z(s/v)\sqrt t\right\rfloor,\qquad
\beta=1+\frac{\log 2}{v}\approx 6.29880.$$

For each fixed real $z$, let $p_z(r,N)$ count the **fraction of all targets** marked within $J_z(r)$ shortcut steps. Put $\kappa=\lim_{r\to\infty}r^2d(r)$ from [the asymptotics chapter](../asymptotics/README.md). The following limits hold along every choice of heights satisfying the indicated lower bound as $r\to\infty$.

| Height condition | Result | Lean theorem |
| --- | --- | --- |
| $N\ge r^{40}$ | $r^2p(r,N)\to\kappa$ | `simultaneous_inverse_square` |
| $N\ge r^{40}$ | $p_z(r,N)/p(r,N)\to\Phi_3(z)$ | `simultaneous_path_clt` |
| $N\ge r^\alpha$ for fixed $\alpha>\beta$, including $6.3$ | $r^2p_z(r,N)\to\kappa\Phi_3(z)$ | `timely_power`, `exponent_bound` |
| $N\ge r^\alpha$ for fixed $\alpha>\beta$ | $\liminf r^2p(r,N)\ge\kappa$ | `simultaneous_lower` |

We have no matching unrestricted upper bound throughout the wider range. The obstruction is long trajectories from exceptional roots.

### A concrete connection to boundedness

At the smaller heights $N=h4^h$ and gains $r=2^h$, convergence of $r^2p(r,N)$ to $\kappa$ even along an unbounded subsequence would imply boundedness of **every ordinary Collatz trajectory**. In fact, fewer than $h$ marked shortcut targets below $h4^h$ for arbitrarily large $h$ would suffice.

An unbounded ordinary trajectory from $x$ would give an unbounded shortcut trajectory from $x$. For every $h>x$, start at the level $2^h x$ and consider $h$ successive doubling intervals $(B,2B]$. A shortcut step at most doubles its input, so the first crossing of each level gives a target in that interval. They are all distinct, below $h4^h$, and marked using the same ancestor $x$. Consequently $r^2p(r,N)\ge1$ for all $h>x$. This contradicts a subsequential limit of $\kappa\le15/16$. The argument appears in `escape_shells`, `escape_diagonal`, `bounded_of_subunit` and `bounded_of_diagonal`.

The simultaneous estimates above do not reach this logarithmic factor above the square scale. Boundedness would still leave the possible existence of other cycles.

## Statement in Lean

All names below are in the namespace `CollatzVisits.Scales`.

* `past r y` requires a qualifying ancestor at some finite time.
* `shortest r y` uses the least witnessing time on this event and is zero elsewhere.
* `standardized r y` is the variable displayed above.
* `lengthCDF z r N` is the fraction of marked targets below $N$ whose standardized value is at most $z$.
* `shortest_path_clt` gives the $N\to\infty$ limit for every $r>1$ and its $r\to\infty$ limit for every real $z$. The final value `normalCDF z` is the measure of $(-\infty,z]$ under Mathlib's `gaussianReal 0 3`.

## Proof guide

### Bound the event and its complement separately

Write $d_n(r)$ for the limiting density of targets hit by some qualifying ancestor within $n$ steps, and $d(r)$ for the unrestricted density. The fixed-horizon multiplier argument from [the asymptotics chapter](../asymptotics/README.md) identifies $d_n$ with `ratio`. Indeed, a word of slope exactly $r>1$ has a positive additive correction, and a word of smaller slope can pass the test only up to a bounded height. See `gain_by_time` and `time_density`.

Put $x=\log r$ and
$$F_n(x)=e^{2x}d_n(e^x),\quad A(x)=e^{2x}d(e^x),\quad G_n(x)=A(x)-F_n(x).$$
Here $d_n$ and $d$ are extended using the multiplier test when $r\le1$, giving $G_n(x)=0$ for $x\le0$. The earlier theorem `profile_limit` gives $A(x)\to\kappa>0$. Define the operator
$$Pf(x)=\tfrac14 f(x+\log 2)+\tfrac34 f(x-\log(3/2)).$$

For $x>0$, splitting the last step by parity gives $F_{n+1}\le PF_n$. The complementary bound $G_{n+1}\le PG_n$ holds everywhere. To see it, take a longer horizon $K+1$ and count only targets missed by time $n+1$. A witness at this larger horizon must come from a predecessor that was missed at time $n$ under the appropriately rescaled test. Otherwise extending that shorter path by one step reaches the target on time. Count the even and odd predecessor sets separately and let $K$ tend to infinity. This argument keeps both inequalities valid even when two predecessors reach the same target. See `gap_count` and `gap_density`.

### Compare with an auxiliary walk

Let $H_n(x)=P^n\mathbf{1}_{x\le0}$. One move is $\log2$ with probability $1/4$ and $-\log(3/2)$ with probability $3/4$. It has mean $-v$. After subtracting this mean and dividing by $s$, the centered move equals $3$ or $-1$ with those same probabilities. Hence its variance is $3$. The statements `walk_eq` and `walk_limit` construct independent copies on a probability space and apply Mathlib's central limit theorem. For $n,x\to\infty$ with $(nv-x)/(s\sqrt n)\to z$, the limit of $H_n(x-B)$ is the same Gaussian CDF at $z$ for every fixed $B$.

For any $\delta>0$, choose $B>0$ so large that $A(x)\le K=\kappa+\delta$ for $x\ge B$ and $K e^{-B}\le\delta$. Since $P\exp=\exp$, one has $H_n(x)+e^x\ge1$. Induction in `early_compare` and `late_compare` now gives, for $x\ge B$ and $b=\log(3/2)$,

$$F_n(x)\le K H_n(x-2B-b)+K e^{-B},$$
$$G_n(x)\le K(1-H_n(x))+5(H_n(x-B)-H_n(x)).$$

For the first bound, the exponential term covers the interval $[B,B+b]$ at every time. Farther right both neighboring points stay above $B$. For the second bound, the last term covers the entire bounded region $0<x\le B$ at time zero using the earlier estimate $A(x)\le5$. The inequality then propagates under $P$.

All the translated $H_n$ terms have the same limit. The second bound gives a lower bound on $F_n=A-G_n$. Letting $\delta$ decrease to zero proves that $F_n/A$ converges to the Gaussian CDF. Finally take $n=\lfloor t+z(s/v)\sqrt t\rfloor$. The lemmas `cutoff_limit` and `deadline_limit` check the change of scale including integer rounding. The theorem `standardized_iff` identifies this event exactly with the CDF test for $L_r(y)$.

### Controlling all hitting times at once

For the joint limits set $h=\lfloor\log_2 r\rfloor$. First take the longer fixed horizon $J=22h$. For targets $y\ge2^{36h}$, the additive correction to any word of length at most $J$ costs a relative factor at most $2^{-h}$. This follows from $3^{22h}\le2^{35h}$. For the finite multiplier test the exact period $3^J$ works from height $3^J$ onward, so the discrepancy in its count is at most $2\cdot3^J$. See `untranslate` and `slope_discrepancy`.

For each missed target restart a witness at its last point $x<y/r$. The next $J$ steps stay above $x$. This forces $x$ into a set of at most $6N\theta^{22h}/2^h$ candidate roots, where $\theta=85/88$. The [sparse visit bound](../README.md) controls the entire future of these roots. Up to height $2^{195h}$ use that bound at the next dyadic height. At greater heights apply a second advance of $192h$ steps to the visited points. This keeps the contribution per candidate root at most $(195h)^2$ however large $N$ is.

Combining these bounds gives an explicit normalized error in `residual`. The two slow terms are constant multiples of

$$(4\theta^{40})^h,\qquad h^2(2\theta^{22})^h.$$

Both bases are strictly less than one. The first comes from the sparse visit bound at $N\ge2^{40h}$, the second from the number of exceptional roots. For unrestricted targets the proof sandwiches the observed normalized count between expressions using $d((1-2^{-h})r)$ and $d(r/(1-2^{-h}))$ with vanishing errors. See `empirical_squeeze`. The fixed Gaussian deadline eventually lies below $22h$, and `adjustment` shows the small shift in $\log r$ leaves its Gaussian limit unchanged.

### Why timely paths permit a wider range

For a finite horizon $J$, start with a word whose slope is at least $r$. Delete initial steps whenever the remaining suffix still has slope at least $r$. The shortened word has slope at most $3r/2$, since a single step has slope at most $3/2$. Its odd count $q$ therefore satisfies $3^q\le2r\,2^J$. A single ternary period no larger than $2r\,2^J$ now works for the entire event. The accepted points in the first period inject into the second period by translation. Counting complete periods then gives a relative error bounded by $4r\,2^J/N$, including the missing initial part. These facts are formalized in `clipped_word` and `relative_slope`.

For actual gains, $J\ge3h$ eventually at the Gaussian deadline. The additive correction of a word of length at most $J$ is at most $(3/2)^J\le(27/32)^h2^{J-h}$. Thus above $2^{J-h}$ it costs a vanishing relative factor. All smaller targets combined contribute at most $2r\,2^J/N$ to the normalized density. The theorem `timely_limit` therefore needs only $r\,2^{J_z(r)}/N\to0$ with heights eventually positive. Since $J_z(r)/\log r\to1/v$, every fixed exponent above $\beta$ suffices. Letting $z$ increase in the lower bound gives `simultaneous_lower` for unrestricted paths.

## Reproduction

Use the pinned Frontier workspace after building `FormalConjectures.Wikipedia.CollatzConjecture`. Run the following from this directory.

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The script creates a clean temporary directory, compiles the dependency chain and the two files in this chapter, and checks all printed axiom reports. Directory overrides are `COLLATZ_CORE`, `REACHABILITY_ROOT` and `ASYMPTOTICS_ROOT`. Set `LEAN_JOB` to a serialization wrapper if needed. [checked.txt](checked.txt) records the Lean version, hashes and dependency audit.

Work by OpenAI GPT-6 using Lean 4.33.1, Mathlib, Python and shell tools. The auxiliary walk uses Mathlib's probability library, including `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`. See the parent chapters for additional context and sources. No priority claim is made. This is direct Lean verification of a partial result, without a Frontier verdict on the full conjecture.
