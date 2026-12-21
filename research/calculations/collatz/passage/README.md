# First-entry times and growing windows

Take either the shortcut Collatz map $T$ or the ordinary map $C$. Set $p=3$ for $T$ and $p=6$ for $C$. Given any $A\subseteq\{0,\ldots,M\}$, define
$$
E(x)=(t,y),\quad t=\min\{j\ge0:F^j(x)\in A\},\quad y=F^t(x).
$$
If the orbit misses $A$, set $E(x)=\bot$. The operation $S$ sends $(t,y)$ to $(t+1,y)$ and fixes $\bot$.

The estimates below are unconditional finite inequalities. They allow $A$ and $M$ to vary with the sample size and do not require any orbit to reach 1. They do not resolve termination or exclude isolated exceptions.

## Main results

### Joint shift in time with the endpoint fixed

Let $X\ge2^n(M+1)$ and $k\ge0$. For any test $0\le g\le1$ on the marked values including $\bot$,
$$
\sqrt{n+1}\left|\sum_{X\le x<pX}
\frac{g(E(x))-g(S^k E(x))}{x}\right|\le c k
$$
for an absolute constant $c$. This is a total variation estimate on the harmonic shell. See [PassageShift.lean](PassageShift.lean), theorem `marked_shifts`.

### Anti-concentration, even for predictions using the endpoint

Now use ordinary counting on $0\le x<N$ with $N\ge 2^{2n}(M+1)$. For each $y$ choose a separate set $W(y)$ of at most $K$ allowed times. A start succeeds if $E(x)=(t,y)$ and $t\in W(y)$. Then
$$
\#\{\text{successful starts}\}\le \frac{c K N}{\sqrt{n+1}}.
$$
Misses do not count as successes. In particular this bounds the count at any single time, uniformly in the time. More generally, if any of the $H$ starts in $[x,x+H)$ can be selected to try the same test, with $1\le H\le 2^m$ and $m\ge1$, the bound becomes
$$
\#\{x<N:\text{some start in the window succeeds}\}
\le \frac{c(K+m)N}{\sqrt{n+1}}.
$$
Here and below $c$ may increase between formulas. See `natural_anti` and `first_time_anti` in [PassageBounds.lean](PassageBounds.lean), and `window_anti` in [PassageTransfer.lean](PassageTransfer.lean).

### Time residues with a growing modulus

Suppose $m,K\ge1$ and $2^{52mK}\le n$, still with $2^{2n}(M+1)\le N$. Choose arbitrary residue sets $W(y)\subseteq\{0,\ldots,m-1\}$, separately for each endpoint. Then
$$
\left|\#\{x<N:E(x)=(t,y),\ t\bmod m\in W(y)\}
-\sum_{\substack{x<N\\ E(x)=(t,y)}}\frac{\#W(y)}{m}\right|
\le\frac{cN}{K}.
$$
Both occurrences of $(t,y)$ refer to the respective finite entry label. This compares the empirical joint law on finite hits with the empirical endpoint law times a uniform time residue. There is no normalization by the probability of hitting an individual endpoint.

Thus the variation error divided by $N$ tends to zero for $m=o(\log\log(N/(M+1)))$ as $N/(M+1)$ grows. The finite constants in the sufficient size condition are large. See `marked_residues` in [PassageMarked.lean](PassageMarked.lean).

## Sharpness and the width of a window

For the remaining results take $A=\{0,\ldots,M\}$ and assume the following moderate-drop regime, called `Band N M s`.
$$
s\ge16,\qquad 2^{2s}(M+1)\le N\le2^{2s+2}(M+1),
\qquad 2^{64s}\le N.
$$
For instance one can take $s=\lfloor\log_4(N/(M+1))\rfloor$ with $M+1\ge N^{31/32}$ and a sufficiently large drop.

### Attaining the single-time scale

For $s\ge1024$ and either clock there exists a finite first-entry time attained by at least
$$
\frac{N}{5304\sqrt{s+1}}
$$
starts below $N$. Together with the upper bound this shows that the largest single-time count has order $N/\sqrt{s+1}$ in this regime. See `first_time_scale` in [PassageSharp.lean](PassageSharp.lean).

### Agreement of the times themselves

A window $[x,x+2^m)$ is *separated by more than* $B$ on a clock if two starts have first-entry times whose difference exceeds $B$. A finite hit and an infinite miss are separated by more than any finite $B$. A window of all misses is never counted. No requirement is imposed on the entrance points.

For $1\le m\le s$, $0\le B<m$, let $D$ count $x<N$ whose window is separated by more than $B$ on **both** clocks. The witnessing pair can in principle depend on the clock. Let $U$ count the same event on **at least one** clock. Put $d=m-B$. Then
$$
\frac{D}{N}\ \ge\
\max\left(\frac{d}{\sqrt{d^2+150s}},\
1-\exp\!\left(-\frac{d^2}{100s}\right)\right)
-10\exp(-s/48)
$$
and, for $s\ge1024$,
$$
\frac{d}{2\sqrt{d^2+150s}}\le \frac{D}{N}
\le\frac{U}{N}\le\frac{c m}{\sqrt{s+1}}.
$$

In particular, the probability of unequal times in a whole window has order $\min(1,m/\sqrt{s})$ on either clock when $s\ge1024$. If $m/\sqrt{s}\to\infty$ with $m\le s$, almost every window is separated by more than $\lfloor(1-\epsilon)m\rfloor$ on both clocks, for each fixed $0<\epsilon<1$. The upper estimate uses only $2^{2s}(M+1)\le N$ and applies even to disagreement of marked labels by `outside_label` and `rare_small`.

See `window_separation` in [PassageSeparate.lean](PassageSeparate.lean), `width_lower` and `width_exponential` in [PassageDiameter.lean](PassageDiameter.lean), and `both_le` and `width_upper` in [PassageTransfer.lean](PassageTransfer.lean).

## Proof guide

### Dilations of advancing labels

More generally, let $l(x)=S(l(Fx))$ above $M$, with an injective shift $S$. For $x\ge2^n(M+1)$ the first $n$ steps are above the barrier until their departure. Synchronous merger by time $n$ implies equal labels. The [pair estimates](../twins/README.md) then make $l$ constant across bounded displacements except at $O(X/\sqrt{n+1})$ starts in $[X,36X)$. This count also bounds exceptions on progressions obtained by multiplying the variable by $2$ or $p$.

Since $F(2i)=i$ and $F(2i+1)=pi+2(p/3)$, comparison at the neighboring starts $2i$ and $2i+1$ and cancellation of $S$ give the approximate relations
$$
l(2i+r)\approx S(l(i))\quad(0\le r<2),
\qquad
l(pi+r)\approx l(i)\quad(0\le r<p).
$$
These are equalities outside explicitly bounded exceptional sets in [PassageRows.lean](PassageRows.lean). For harmonic sums, replacing each residue denominator by the scaled coarse denominator costs $O(1/X)$ by telescoping. For ordinary means there is no such rounding cost. See [PassageWeights.lean](PassageWeights.lean) and [PassageLaw.lean](PassageLaw.lean).

Compare the harmonic sums on $[X,pX)$ and $[2X,2pX)$. Their difference is also the difference of the sums over $[X,2X)$ and $[pX,2pX)$, which is small by dilation by $p$. Dilation by $2$ thus implements an approximate shift on the same shell. For anti-concentration, take the score on $(t,y)$ to be the number of allowed times in $W(y)$ at least $t$, divided by $K$. The decrease under one shift is the success indicator divided by $K$. See [PassageTargets.lean](PassageTargets.lean). Passing to unweighted prefix counts uses the smaller shell $[X,2X)$, then dyadic summation.

### Elementary approximation of a prescribed time residue

To shift time by $r$ modulo $m$, compare ordinary averages at scales $2^{mi+r}$ and $p^j$. The ratio can be placed in $[1,1+1/K]$ with $mi+r+j\le2^{25mK}$. The proof uses only integer arithmetic.

1. Put the $6K+1$ mantissas of $2^{ma}$ in base $p$, $0\le a\le6K$, in bins of width $1/K$. Two share a bin. Subtracting the exponents gives distinct powers $x=2^{ma}$ and $y=p^b$ with both ratios at most $1+1/K$. Equality is excluded by the factor $3$.
2. If $y>x$ use powers of $y/x$ to cross $2^r$. If $x>y$ use powers of $x/y$ to cross $(p/2)^r$. Take the endpoint of the last step that gives the desired orientation. A discrete Bernoulli inequality bounds the number of steps since $|x-y|\ge1$. See [PassageCrossing.lean](PassageCrossing.lean), [PassagePigeonhole.lean](PassagePigeonhole.lean) and [PassageExponents.lean](PassageExponents.lean).
3. The means on these nearby dyadic shells differ by at most $4/K$. Pull the two averages back by the dilation estimates. This costs at most $c2^{25mK}/\sqrt{n+1}$. Sum over dyadic shells and average the resulting shifts over $r<m$. See [PassageIterate.lean](PassageIterate.lean), [PassagePeriodic.lean](PassagePeriodic.lean) and [PassageMod.lean](PassageMod.lean).

### Central times

Write $q_j(x)$ for the number of odd departures in the first $j$ shortcut steps. For $2^k\le N$ the fraction of starts below $N$ with $|2q_j(x)-j|>L$ for some $j\le k$ is at most $4\exp(-L^2/(2k))$. The proof conditions on the initial parity of an odd arithmetic progression on each complete dyadic block. Exponential tests of the two signs use $\cosh z\le\exp(z^2/2)$. See [PassagePeak.lean](PassagePeak.lean) and [PassageGood.lean](PassageGood.lean).

For $k=24s$ and $L\le s$ every other start has entered by shortcut time $k$, and hence by ordinary time $48s$. Indeed, use the affine bounds
$$
3^{q_j(x)}x\le 2^j T^j(x)\le3^{q_j(x)}(x+2^j)
$$
and $2\cdot3^3\le4^3$. At first entrance from above, the terminal value lies between $(M+1)/2$ and $M$. Comparing the affine bounds for two good starts in the upper half of the prefix confines their shortcut times to distance $18+12L$ and their ordinary times to distance $27+19L$. Taking $L=16(\lfloor\sqrt{s}\rfloor+1)$ leaves at least $N/4$ such starts. A pigeonhole argument gives the stated lower bound. See [PassageBand.lean](PassageBand.lean), [PassageRange.lean](PassageRange.lean) and [PassageCentral.lean](PassageCentral.lean).

### A persistent gap between two members of a window

For each window $[x,x+2^m)$ choose $u$ divisible by $2^m$ and $v\equiv-1\pmod{2^m}$. Their first $m$ shortcut bits are respectively all even and all odd. Holding $x\bmod 2^m$ fixed, their outputs at step $m$ are odd-step progressions in the quotient $\lfloor x/2^m\rfloor$.

Start a walk at $d=m-B$. Add the odd bit from the trajectory of $v$, subtract the odd bit from that of $u$, and stop at zero. On dyadic blocks, conditional on the bits read, the walk either pauses or moves by a fair $\pm1$. At time $k$, the remaining height $Z$ has
$$
\mathbb E Z=d,\qquad \mathbb E Z^3\le d^3+3kd.
$$
The Lean proof combines the two moments by testing $Z^3-3R^2Z$ with $R=\sqrt{d^2+3k}$. Since the polynomial is at least $-2R^3$ for nonnegative $Z$ and vanishes at zero, survival has probability at least $d/R$. The exponential test gives the second lower bound $1-e^{-d^2/(2k)}$. See [PassageAlive.lean](PassageAlive.lean), [PassageRetain.lean](PassageRetain.lean), [PassagePair.lean](PassagePair.lean) and [PassageBlocks.lean](PassageBlocks.lean).

Take $k=50s$. On survival, $q_j(v)\ge q_j(u)+B+1$ for $m\le j\le m+k$. Exclude the initial segment
$$
x<2^m(M+1)+4\cdot2^{m+50s}.
$$
Then neither member enters by $m$, and $2(u+2^j)\le3v$ for $j\le50s$. The affine bounds force $T^j(v)\ge2^{B+1}T^j(u)$ throughout $m\le j\le50s$. If $u$ enters by then, $v$ needs more than $B$ further shortcut steps. The ordinary time also differs by more than $B$ because it includes the excess odd steps. If $u$ is still above the barrier, compare it instead to $x$, which entered by shortcut time $24s$ outside the previously controlled bad set. See [PassageJump.lean](PassageJump.lean). The discarded prefix, incomplete dyadic block and bad parity event together cost at most $10e^{-s/48}$ of the sample.

For the upper bound use early simultaneous mergers by step $s$ on [whole windows](../windows/README.md). Outside one set of size $O(mN/\sqrt{s+1})$, the starts are all above the necessary barrier and the labels agree throughout the window, simultaneously for both clocks and all admissible target sets. See [PassageRare.lean](PassageRare.lean).

## Replay and attribution

Use the pinned Lean environment described in the [parent chapter](../README.md). From this directory run

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The script builds the required parent, [twins](../twins/), [windows](../windows/) and local modules in a fresh temporary directory. It treats warnings as errors and checks every requested axiom report from [AuditPassage.lean](AuditPassage.lean). See [checked.txt](checked.txt) for hashes and reports. This is direct Lean verification of partial results, with no Frontier checker verdict on the full conjecture.

Developed by OpenAI GPT-6 in the collaborative Collatz investigation with Lean, Mathlib, Formal Conjectures, Python and shell tools. The elementary reciprocal-weight estimates in [PassageWeights.lean](PassageWeights.lean) adapt the parallel Collatz transfer work in the same investigation.

## Related work

OpenAlex abstracts for [Quantitative synchronization of Collatz trajectories](https://doi.org/10.5281/zenodo.23268754), [Exact rates in Collatz synchronization](https://doi.org/10.5281/zenodo.23268750), [Late synchronization and the geometry of Collatz families](https://doi.org/10.5281/zenodo.23268752), [Gaussian but not locally Gaussian](https://doi.org/10.5281/zenodo.23252396) and [The stochastic 3x+1 model is a theorem](https://doi.org/10.5281/zenodo.23268764) describe related merger rates, family behavior and fine stopping-time distributions. The harmonic shift bound here uses a specific sampling interval and weights. It does not imply a smooth single-step histogram under ordinary counting on a prefix. The citations give context and imply no judgment about the preprints' proofs or priority.
