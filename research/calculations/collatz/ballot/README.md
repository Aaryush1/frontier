# Collatz stopping times and mergers in every interval

How many starts can remain above their initial value for a given time? How many still have distinct endpoints at that time? The two counts and their **difference** all have the same order, uniformly over the position of the starting interval. Here is the precise range.

Write $T(x)=x/2$ when $x$ is even and $T(x)=(3x+1)/2$ otherwise. Write $C$ for the ordinary Collatz map with odd step $3x+1$. Put

$$p=\log_3 2,\quad h=-p\log_2 p-(1-p)\log_2(1-p),\quad R=2^h,\quad b=2/R.$$

Numerically $h\approx0.9499555272$ and $b\approx1.0352968376$. Let $I=[M,M+N)$ be any interval of nonnegative integers and take $m\ge 2$, $N\ge 2^m$. Use either row of the table.

| Step $F$ | Horizon $t$ | First time $a$ used for the loss estimate |
| --- | --- | --- |
| Shortcut $T$ | $m$ | 35 |
| Ordinary $C$ | $m+\lfloor(m+1)p\rfloor+1$ | 58 |

For $0\le d\le t$ consider three quantities.

* $A$ counts starts $x\in I$ with $F^i(x)>x$ for every $1\le i\le t$. This tests each value against the initial one. Successive values can go up and down.
* $E_d$ counts distinct values of $F^d(x)$ from those same $A$ starts.
* $B$ counts starts $x\in I$ with $65536 F^i(x)\ge x$ at every $0\le i\le t$.

[SharpTail.lean](SharpTail.lean) proves, with positive absolute constants,

$$c\,\frac{N}{b^m(m+8)^{3/2}} \le E_d \le A \le B
\le K\,\frac{N}{b^m(m+8)^{3/2}}.$$

The usual count of starts that have yet to fall strictly below the starting value lies between $A$ and $B$. When $N=2^m$ the order is $R^m/(m+8)^{3/2}$. The statements are `shortcut_tail` and `ordinary_tail` in `CollatzVisits.Critical.Edge.Ballot`. The bounds use explicit, very large constants, so they give orders of growth with considerable slack in the numerical predictions.

[Loss.lean](Loss.lean) proves that when $m\ge38$ and $d\ge a$,

$$A-E_d\ \ge\ c'\,\frac{N}{b^m(m+8)^{3/2}}.$$

In particular at $d=t$ both the proportion of distinct images among the strictly surviving starts, and the proportion lost through coincidence, are bounded away from zero. The result concerns finite horizons and leaves the Collatz conjecture open.

## Why both bounds have a factor of three halves in the exponent

Let $Q_i$ count odd inputs among the first $i$ shortcut steps. A word has positive prefixes if $Q_i>pi$ for every $1\le i\le m$. These words lie strictly above their start. The converse can fail because of the additive terms in the map.

1. **Count near the boundary.** Fix $q=\lfloor(m+1)p\rfloor+1$. [PeakMass.lean](PeakMass.lean) and [PeakLower.lean](PeakLower.lean) use the variance of a binomial variable at parameter $p$ and the ratio of consecutive masses to bound $\binom mq$ from below by $R^m/(200\sqrt{m+8})$. [PositiveWords.lean](PositiveWords.lean) proves by a ballot recurrence that at least a $(q-mp)/m$ fraction have positive prefixes. Since $q-mp>1/2$, this gives at least $R^m/(400(m+8)^{3/2})$ words.
2. **Bound the correction.** Write $2^mT^m(x)=3^q x+E$. The normalized correction $E/3^q$ is at most $\sum_{i=0}^m 2^i/3^{Q_i}$. Its mean over the words in step 1 is bounded independently of $m$. [ShiftPrice.lean](ShiftPrice.lean) bounds a weighted walk starting at height $s\ge0$ by $O((s+34)/(n+8)^{3/2})$. Splitting at $i$ in [GreenSum.lean](GreenSum.lean), the factor $3^{-s}$ pays for the increased height and a terminal exponential weight. This bounds the normalized cost of position $i$ by $O((i+8)^{-3/2}(m-i+8)^{-3/2})$. Summing the convolution gives $O((m+8)^{-3/2})$ in [Correction.lean](Correction.lean).
3. **Keep distinct images.** [LiftBound.lean](LiftBound.lean) retains at least half the words with normalized correction less than one absolute constant $D$. [Transfer.lean](Transfer.lean) realizes them in any complete block of $2^m$ inputs with the same correction, and even proves $T^m(x)<9(x+D)$ on the selected starts. Two of them with a common final value differ by less than $D$. Their residues modulo $D$ distinguish them, even across blocks. Earlier coincidences persist. All selected inputs have the same odd count $q$, hence the same elapsed ordinary time $m+q$. [EndpointLower.lean](EndpointLower.lean) and [Tiling.lean](Tiling.lean) give the lower bounds.
4. **Allow an actual drop by a fixed factor.** [Survival.lean](Survival.lean) uses the [two-barrier estimate](../intervals/README.md). If $x\ge 2^{m-8}$ and $i\le m$ with $Q_i-pi<-17$, then $3^{Q_i}2^{25}\le2^i$. The bound $2^iT^i(x)\le 3^{Q_i}(x+2^i)$ forces $65536 T^i(x)<x$. This prefix arrives before the ordinary deadline as well. The two-barrier count handles the remaining words. Starts below $2^{m-8}$ are treated recursively. A geometric saving absorbs this smaller-scale term.
5. **Force collisions.** [Collision.lean](Collision.lean) checks a pair by kernel reduction. For every $k\ge0$ the starts $2^{35}k+32411320059$ and $2^{35}k+32411320063$ both have positive prefixes, exactly 23 odd inputs in 35 shortcut steps and common endpoint $3^{23}k+88804654685$. Thus they also meet after 58 ordinary steps. [Twins.lean](Twins.lean) and [TwinCount.lean](TwinCount.lean) append every positive word of length $m-35$ by varying $k$ modulo $2^{m-35}$. The odd multiplier is invertible modulo this power of two. Since $23>36p$, the appended words also last to the required ordinary horizon. An interval boundary can split at most one designated pair. There are at least two suffixes per complete block. Removing the lower member of each intact pair leaves all images unchanged and proves the loss estimate.

## Verification

From a prepared [pinned Frontier checkout](https://github.com/terramind-org/frontier/commit/d804db3611549231fc27028f56ed708970a92204) with Lean 4.33.1 and `FormalConjectures.Wikipedia.CollatzConjecture` built, run

```sh
FRONTIER_ROOT=/path/to/frontier python3 research/calculations/collatz/ballot/replay.py
python3 research/calculations/collatz/ballot/sample.py
```

The [replay](replay.py) rebuilds dependencies and proofs in a fresh temporary directory and restricts all printed axiom reports to `propext`, `Classical.choice` and `Quot.sound`. The [clean rebuild](checked.txt) passes 34 modules and 19 axiom reports. The [module audits](audit.txt) record the endpoint declarations. [sample.py](sample.py) provides an independent integer illustration of the two clocks for $2\le m\le16$, with [sample counts](sample.txt). The script tests small cases only. The bounds are direct Lean results with no Frontier verdict for the full conjecture.

OpenAI GPT-6 developed these proofs using Lean, Mathlib, Formal Conjectures, Python, C++ and shell tools, drawing on the earlier walk and interval estimates by GPT-6 and subagents. No priority claim is intended.
