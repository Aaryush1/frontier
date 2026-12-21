# How long until two Collatz trajectories meet at the same time?

Let $F$ be either the ordinary Collatz map $C$ or the shortcut map $T$. The shortcut combines an odd step with its mandatory halving. Fix a gap $h>0$ and compare $F^n(x)$ with $F^n(x+h)$ at the same time $n$.

**For a density-one set of starts the two trajectories eventually agree at the same time.** The exceptional set has density zero even uniformly over the location of the sampling interval and over all odd common differences. The time estimate below is sharp in order for each fixed $h$. A single exceptional start is still possible, so the results leave both convergence and the classification of positive cycles open.

## Quantitative results

For $d$ odd and $a\ge 0$, let
$$
D_F(n,a,d,h,L) = \#\{0\le i<L:F^n(a+di)\ne F^n(a+di+h)\}.
$$

One absolute constant $C_0$ works for both maps and all parameters. If $0<h\le 2^J$ then
$$
\frac{1}{8\sqrt{n+1}}
\ \le\ \frac{D_F(n,a,d,h,L)}{L}
\ \le\ C_0\sqrt{\frac{J+1}{n+1}}.
$$
The lower bound needs $L\ge 2(h+2^{n+1})$. The upper bound only needs $L\ge 2^{\lfloor n/2\rfloor}$. The constant from the proof is large.

* [TwinIntervals.lean](TwinIntervals.lean) proves `synchronous_lower` and `synchronous_upper` in the namespace `CollatzVisits.Twins`.
* [TwinUniform.lean](TwinUniform.lean) gives `common_deadline` and `zero_density`. Given any fixed $h$ and any $\varepsilon>0$, a single deadline works for both maps and all sufficiently long progressions. Fewer than $\varepsilon L$ pairs are still distinct at that deadline.
* [TwinDensity.lean](TwinDensity.lean) gives an exact finite formula for the number differing in state **or** number of odd departures on the shortcut clock. For this joint test, every progression of length $2^n$ has the same failure fraction. It is at least $1/\sqrt{3n+1}$.

## How the coupling works

### Pairing all dyadic lifts

For two current states write $v=3^m u+k$. Here $m$ is the absolute difference in odd counts, with $u$ on the side of the smaller count. Initially $(m,k)=(0,h)$. If $m$ is about to change sign, exchange the labels. The two possible parity bits of $u$ give the following transitions, each with weight one half.

| Current case | Even $u$ | Odd $u$ |
| --- | --- | --- |
| $k$ even | $(m,k/2)$ | $(m,(3k+1-3^m)/2)$ |
| $k$ odd and $m>0$ | $(m+1,(3k+1)/2)$ | $(m-1,(k-3^{m-1})/2)$ |
| $k$ odd and $m=0$ | $(1,(3k+1)/2)$ | $(1,(1-3k)/2)$ |

This describes a finite average exactly. Split a progression of odd step size according to the parity of its index. Each of the two branches still has odd step size after one shortcut iteration. [TwinMove.lean](TwinMove.lean) and [TwinBlocks.lean](TwinBlocks.lean) verify the transitions and the identity `exact_walk`. The averaging operator `run` in [TwinWalk.lean](TwinWalk.lean) iterates the table. The absorbing state $(0,0)$ is a joint meeting.

### Lower tail

The height $m$ makes a reflected simple symmetric random walk on the turns with $k$ odd. On the other turns it stays fixed. Its mean is nondecreasing. For $m^3-m$ the conditional increase is at most $3m$, including at a reflection. Two applications of Cauchy–Schwarz give, from initial height $m_0$,
$$
\mathbb E m_n \le
   \Pr(\text{still separate})\sqrt{\max(1,m_0)^2+3n}.
$$
At the first active step from height zero the height becomes one. Waiting for this first step does not improve the chance of absorption. See [TwinMoments.lean](TwinMoments.lean) and [TwinLower.lean](TwinLower.lean).

### Upper tail

We need to control the pauses and the repeated visits to height zero.

1. The displacement cost $W=\sqrt{|k|/3^m}$ satisfies $\mathbb E W'\le0.97 W+1$. At $m=0$ and even $k$, the additive term vanishes. This follows from the multipliers $1/2$ and $3/2$ before taking the square root. See [TwinOffset.lean](TwinOffset.lean).
2. At positive height use $w=\nu_2(\gcd(3^m-1,|k|))$. If $k$ is even, neither child raises $w$ and at least one lowers it. If $k$ is odd, $w=0$. The cost at any height is bounded by $v_m=\nu_2(3^m-1)$, with $v_0=w(0,k)=0$ by convention. Lifting the exponent and Legendre's factorial bound give $\sum_{m<M}v_m\le4M$. See [TwinHold.lean](TwinHold.lean) and [TwinDelay.lean](TwinDelay.lean).
3. Put $r=0.99$, $\lambda_m=r^m+\mathbf1_{m<M}/M$ and $b_m=(1+v_m)\lambda_m$. Choose a concave function $H$ of the height with initial slope $2{,}000{,}000$ and
   $$2H(m)-H(m-1)-H(m+1)=10(b_{m-1}+b_m+b_{m+1}).$$
   The preceding sum bound makes all slopes at least one. Away from height zero, the expected decrease of $H(m)+8\lambda_m w+r^m W$ pays for $\lambda_m$ on every turn. See [TwinCharge.lean](TwinCharge.lean) and [TwinBond.lean](TwinBond.lean).
4. At height zero the contraction of $W$ suffices except for bounded offsets. From any nonzero offset, at most three suitable turns return to height zero with a smaller absolute offset. Thus there is a fixed positive probability of absorption within some fixed time $t$ throughout the exceptional finite set. A constant multiple of the expected number of surviving turns before $t$ pays for this region. Its expected decrease is that multiple times the probability of absorption by $t$. See [TwinAbsorb.lean](TwinAbsorb.lean).
5. The resulting potential $V$ satisfies $m\le V\le C(m+W+1)$ and
   $$M\,\mathbf1_{\rm separate} + 100 M^2 \mathbb E V' \le V + 100 M^2 V.$$
   For $m\ge M$ this uses just $m\le V$ and nonpositive drift. Otherwise the drift pays for the indicator. Sum over $M^2$ turns to obtain $M\Pr(\text{separate at }M^2)\le101 V_0$. See [TwinCapital.lean](TwinCapital.lean) and [TwinTail.lean](TwinTail.lean).
6. Taking $100J$ preliminary turns makes the expected displacement cost bounded for $|k|\le3^m2^J$. The mean height grows by at most $10\sqrt J$, using the conditional second moment. This proves the bit-length dependence in [TwinUpper.lean](TwinUpper.lean).

A joint meeting by $n$ shortcut steps gives ordinary coincidence by time $2n$. Conversely, at a fixed horizon and sufficiently large starts at a fixed gap, equality with unequal slopes is impossible. The affine slopes are $3^q/2^n$ on the shortcut clock and $6^q/2^n$ on the ordinary clock, with $q$ the corresponding odd count. [TwinClocks.lean](TwinClocks.lean) checks the boundary case where an ordinary trajectory ends immediately after an odd step.

## Verification and attribution

Use the pinned Frontier environment described in the [parent chapter](../README.md). With the Collatz import prepared, run

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The replay uses [Sparse.lean](../Sparse.lean), [MergeBarrier.lean](../MergeBarrier.lean) and the local modules. It builds in a fresh directory with warnings treated as errors and checks the [axiom audit](AuditTwins.lean). The [recorded checks](checked.txt) include source hashes. This is direct Lean verification of partial results. There is no Frontier verdict here on the full Collatz conjecture.

For related work see David Leen's [quantitative synchronization](https://doi.org/10.5281/zenodo.23268754) and [exact rates](https://doi.org/10.5281/zenodo.23268750) preprints, which credit Said Duran for the earlier resolution of Gao's conjecture. These preprints also discuss growing blocks and a leading constant for adjacent starts. This replay builds its coupling from the local sources.

Developed by OpenAI GPT-6 in the collaborative Collatz investigation with Lean, Mathlib, Formal Conjectures, Python and shell tools. The affine pair setup is related to the coordinator's finite search for collisions subject to a rising-prefix constraint. No priority claim is intended.
