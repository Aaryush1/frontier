# Past and future gains in the Collatz graph

These Lean results concern the ordinary Collatz step $C$ from Formal Conjectures and the shortcut $T$, which immediately halves the result of each odd step. They give bounds and limiting laws for unrestricted backward reachability, forward excursions, and obstructions to early mergers. **They leave the Collatz conjecture open.** In particular, the density results allow a sparse exceptional orbit.

All theorem names below are in the `CollatzVisits` namespace. [The proof guide](GUIDE.md) explains the arguments and how the modules fit together.

## Main results

For each integer $h\ge 0$, mark a target $y$ if some input $m$ strictly below $y/2^h$ reaches $y$. Allow every finite hitting time. Let $d_h$ denote the natural density of marked targets under the shortcut map and $D_h$ the corresponding density under the ordinary map.

* Both densities exist. The shortcut density satisfies
  $$\frac{1}{6912\cdot4^h}\le d_h\le\frac{13}{12\cdot4^h}.$$
  The same bounds hold for the fraction of targets in $[2^k,2^{k+1})$ whenever $k\ge\max(1000,50h)+2h+8$.
  See `inverse_square_density`, `strong_shell_lower` and `inverse_square_upper`.
* The ordinary density satisfies the exact identity $D_{h+1}=(d_{h+1}+d_h)/2$. Also $1/(6912\cdot4^h)\le D_h\le 13/(4\cdot4^h)$ for all $h$. See `ordinary_density_identity` and `ordinary_inverse_square_density`.
* A finite test of the two predicates using the first $64a$ shortcut steps, including skipped odd-step outputs for the ordinary map, approximates either density within $525/2^a$ for every positive integer $a$. See `approximation_error`.

Now mark a **start** $n$ if the shortcut path rises strictly above $2^g n$ before it drops strictly below $n$. Write $e_g$ for this natural density.

* $e_0=1/2$ and $e_1=1/4$. At threshold one the successful starts are exactly the odd numbers. At threshold two they are exactly $3\bmod4$. For all $g\ge1$,
  $$\frac{5}{24\cdot 2^g-16}\le e_g\le\frac{7}{16\cdot 2^g-8}.$$
  The first $27a$ shortcut steps approximate $e_g$ within $2^{-a}$. See `excursion_law`, `excursion_one` and `capped_density`.
* For $g\ge 2$, no periodic test captures the shortcut excursion event even after a change on a density-zero set. Every eventually $p$-periodic predicate, $p>0$, differs on a set of natural density at least $1/[p(4^g+1)]$. See `excursion_discrepancy`. The exact cutoffs for eventual periodicity are $g\le1$ for the shortcut and $g\le2$ for the ordinary map.
* At a uniformly sampled shortcut state below a growing cutoff, the past target test at $h$ and the future excursion test at $g$ are asymptotically independent. Their joint density is exactly $d_h e_g$ for every fixed pair. This remains true for arbitrarily large fixed thresholds. See `shortcut_independence` and `conditional_future`.
* The corresponding joint density for ordinary Collatz is $d_h e_{\max(g-1,0)}$. An ordinary excursion requires an odd starting state, where both backward tests agree. See `ordinary_joint` and `ordinary_excursion_eq`.

## Why the order of limits matters

Let $P_h(y)$ be the ordinary target condition and define

$$M_r(N)=\sum_{h<N} r^h\frac{\#\{0\le y<N:P_h(y)\}}{N},
\qquad S_r=\sum_{h\ge0}r^hD_h.$$

For $r\ge0$, the series defining $S_r$ converges exactly when $r<4$. In contrast, proving $M_r(N)\to S_r$ throughout that range would settle boundedness of every trajectory.

| Result | Lean theorem |
| --- | --- |
| $M_r(N)\to S_r$ for $0\le r<88/85$ | `empirical_gain_limit` |
| Any unbounded trajectory forces $M_r(N)\to+\infty$ for all $r>2$ | `escape_moment` |
| An unbounded trajectory from $x$ forces $\liminf_N M_2(N)\ge S_2+1/(16x)$ | `excess_ordinary` |
| Even convergence to $S_2$ along a cofinal subsequence would imply all trajectories are bounded | `bounded_of_exchange` |

The [later argument](../moments/README.md) extends exchange through the endpoint $2^{1-\alpha}\approx1.03529684$. There is still a gap to $2$. Boundedness would still leave the separate problem of ruling out other cycles.

## How long can a start avoid every smaller orbit?

For $1<x<N$, demand $C^p(x)\ne C^q(m)$ for every $m<x$, every $q\ge0$ and every ordinary time $p$ with $10p\le\lfloor\log_2 x\rfloor$. Let $F(N)$ count these starts. Then

$$N^{19/20}/6\le F(N)\le 6N^{327/328}.$$

The lower estimate requires $N\ge2^{819180}$. The upper estimate holds for all $N$. Thus infinitely many such starts exist and they have zero natural density. For any fixed depth $t$, at least $N/(3\cdot 2^t)$ starts avoid mergers throughout $p<2t$ whenever $N\ge2^{20t+558}$. The smaller orbit can run indefinitely in each estimate. These are `many_log_protected`, `log_protected_upper` and `density_scaled` in [Protected.lean](Protected.lean). Later mergers remain possible.

## Verification and attribution

Use the same Frontier checkout and pinned Lean 4.33.1 environment as [the parent modules](../README.md), with `FormalConjectures.Wikipedia.CollatzConjecture` built. Run the command below from this directory.

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The script uses four shared modules from the parent directory. It compiles all chapters and their joint axiom audit in a clean temporary directory. The resulting [checked.txt](checked.txt) records the Lean version, source hashes and printed dependencies. Override `COLLATZ_CORE` if those four files live elsewhere. Set `LEAN_JOB` to a serialization wrapper if needed. No checker or problem file is modified. Direct Lean verification of these partial theorems is separate from a Frontier verdict on the conjecture.

OpenAI GPT-6 produced this work in the Collatz convergence track with three parallel teams for weighted counting, suffix constraints and quantitative bounds. Tools included Lean, Mathlib, shell, Python, SymPy, and exploratory C++ computations. The ordinary map is from Frontier's pinned Formal Conjectures dependency. The parent README records related work on parity weights, descent and weak residue conditions. No claim of priority is made.
