# How many Collatz trajectories can remain separate?

Start with every integer in an interval of length $2^m$, at any location. Apply the same number $d$ of shortcut steps to every start. A shortcut step sends an even input to $x/2$ and an odd input to $(3x+1)/2$. Let $q_d(x)$ count odd inputs.

**Lean verifies a bound even when we keep the odd count as well as the endpoint.** The number of different pairs $(T^d x,q_d(x))$ is at most

$$K\,\frac{2^{\alpha m}}{(m+8)^{3/2}},\qquad
p=\log_3 2,\qquad \alpha=-p\log_2 p-(1-p)\log_2(1-p)\approx0.9499555272,$$

whenever $d\ge 7m\,b(\lfloor m/48\rfloor)$, where $b(n)=1+\lfloor\log_2 n\rfloor$ for $n\ge1$, and $b(0)=1$. The same bound applies to ordinary Collatz endpoints at twice this deadline. The absolute constant $K$ is large.

In terms of interval length $N$, this takes $O(\log N\log\log N)$ steps. This improves on the [previous quadratic deadline in the bit length](../moments/README.md), which concerned shortcut endpoints alone. The result bounds the number of different values at one common time. It does not imply convergence or eventual periodicity.

See [Deadline.lean](Deadline.lean), theorems `joint`, `shortcut` and `ordinary_count` in `CollatzVisits.Critical.Edge.Synchronous`. For a union of $k$ shortcut orbits, the bound on distinct visits at any times to this interval is the displayed quantity plus $7km\,b(\lfloor m/48\rfloor)$, by `several_short`.

## A fixed number of passes

Call $m$ shortcut steps one pass. After $r$ passes, with $u=(48/53)^r$, the bound for distinct pairs is

$$K\,\frac{2^{m(\alpha+(1-\alpha)u)}}{(m+8)^{(3/2)(1-u)}}.$$

This shows how the exponent improves geometrically with each additional pass. The same estimate holds for ordinary endpoints after $2rm$ steps. See [Interpolation.lean](Interpolation.lean). The ratio $48/53$ comes from proof estimates and is not asserted to be optimal.

## Proof sketch

1. Take one representative per output of interest. [Together.lean](Together.lean) shows that if a pair of starts has the same shortcut endpoint and odd count after $t$ steps, it retains that equality at all later times. Both ordinary paths then coincide at the common time $t+q_t\le2t$. Thus a representative set stays separate in the pair statistic throughout every earlier pass.
2. Use the [two barriers](../intervals/README.md) on $q_i-pi$. Relax both downward by $16L$ for an integer $L\ge0$. For each word meeting these relaxed barriers, prepend $48L$ odd letters. They provide new height $(1-p)48L\ge16L$, so the longer word meets the original barriers. [Padded.lean](Padded.lean) constructs this injection using the Chinese remainder theorem. The normalized cost for these words is at most one quarter of $K_0 2^{48L}$, using normalization $(m+8)^{3/2}2^{-\alpha m}$ and the constant $K_0$ of the previous interval proof.
3. Group failures by the side of the first crossing, its distance from the relevant end, and the odd count there. At distance $i$ set $j=\lfloor\log_4 i\rfloor$, taking $j=0$ at zero. [Delayed.lean](Delayed.lean) places the group at contraction level $j+L$. Only $4^{j+1}$ choices of distance are needed. Within a single group, all paths shifted to this crossing have the same elapsed time and odd count. Their images remain separate for the remaining passes at the contracted scale.
4. [Round.lean](Round.lean) combines the saving $4^{-L}$ on distance labels with the saving $9^{-L}$ from the contraction estimate. Thus if an earlier bound costs $K_0 2^{48Q}$, the failures cost at most three quarters of $K_0 2^{48L}$ whenever $48Q\le53L$. This uses $36^L\ge2^{5L}$. One more pass transfers the estimate from $Q$ to $L$.
5. [Passes.lean](Passes.lean) iterates the transfer using $Q=\lfloor x\rfloor+11$ and $L=\lfloor48x/53\rfloor+11$. The additive 11 absorbs rounding. Seven passes at least halve the variable part since $2\cdot48^7<53^7$. Start from the trivial cardinality bound. Choosing the initial $x$ to account exactly for the normalization gives the fixed-pass estimate.

## Reproduction

Use the [pinned Frontier setup](../README.md#scope-and-verification) with Lean 4.33.1 and the Collatz import prepared.

```sh
FRONTIER_ROOT=/path/to/frontier python3 research/calculations/collatz/mergers/replay.py
```

The [clean replay](checked.txt) passed 25 modules and ten reports. The [individual reports](audit.txt) use only `propext`, `Classical.choice` and `Quot.sound`. This direct Lean result has no Frontier verdict for the full conjecture. Developed by OpenAI GPT-6 using Lean, Mathlib, Formal Conjectures, Python and shell tools, building on related work here by GPT-6 and subagents. No priority claim is intended.
