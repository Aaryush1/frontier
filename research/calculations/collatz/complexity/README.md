# Periodic pieces, local minima and parity words in Collatz trajectories

This is a collection of **partial results** about the Collatz conjecture. The main results are unconditional theorems in [Conclusions.lean](Conclusions.lean). The proofs allow both nontrivial periodic trajectories and unbounded trajectories.

Let $C$ be the [ordinary Collatz step](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/CollatzConjecture.lean). The shortcut $T$ sends an even $x$ to $x/2$ and an odd $x$ to $(3x+1)/2$. A parity word records the parity of the successive inputs. A primitive cycle is a positive periodic trajectory traversed once, with its least positive period $t$. The starting point may be any point on that cycle.

## How complicated must the word be?

Split $t$ consecutive letters into $n$ nonempty segments. Each segment may repeat **its own** template, ending in a partial copy if needed. Every template has period at most $P$. For example, two different segments could be the words `11011011` and `01010` with periods three and two. This condition concerns repeated parities, without requiring the states themselves to repeat.

Fix nonnegative integers $A,b$. Let $P^{b+1}\le t^b$. The following conclusions hold for all sufficiently large $t$, with the threshold depending on the fixed parameters.

* **Cycles.** For either $T$ or $C$, every such description of a primitive cycle requires $n>A\lfloor\log_2 t\rfloor$ segments. For example, the bound allows a separate template as long as $t^{99/100}$ in each segment. See `cycles` and `raw_cycles`.
* **Nonrepeating trajectories.** For any fixed initial value giving a nonrepeating shortcut trajectory, the same bound holds on every sufficiently long prefix (`nonrepeating`).
* **Strict local minima.** In a shortcut cycle the number of strict local minima exceeds $A\lfloor\log_2 t\rfloor$ (`local_minima`). This conclusion also holds on every shortcut trajectory from $0<x\le 2^{D(\lfloor\log_2 t\rfloor+1)}$ for fixed $D$ and sufficiently large $t$, with no condition on the future (`frequent`). The count uses the triples starting at times $0$ through $t-1$, so the last triple ends at $t+1$.

## How high can the trajectory rise?

Write $J$ for the number of odd shortcut inputs before time $t$. For every fixed $A,D$ and positive start in the preceding size range, `peak` gives

$$
t^A (T^j(x)+1) \le (3/2)^J \qquad (0\le j\le t)
$$

for all sufficiently large $t$. On a primitive shortcut cycle the same estimate holds with $J$ replaced by $\lfloor\log_3(2^t)\rfloor$, at every time, uniformly in the origin (`cycle_peak`). Thus the bound improves the elementary exponential envelope by any prescribed polynomial factor.

This controls repeated parity blocks. Two inputs below $2^w$ with identical next $w$ parity letters must be equal. For an injective trajectory, let $p_x(w)$ count all distinct length-$w$ factors in its infinite parity sequence. For every fixed $A$, eventually

$$
p_x(w)>
\left\lfloor w\frac{\log 2}{\log(3/2)}\right\rfloor
 + A\lfloor \log_2 w\rfloor .
$$

The linear coefficient is about $1.70951$. In fact all the blocks starting at consecutive positions from zero through the right-hand side are distinct (`first_repeat` and `factor_growth`). The blocks may extend beyond that range of starting positions. On a primitive shortcut cycle all $t$ offsets give distinct length-$w$ blocks as soon as

$$
w+\lfloor\log_3(2^t)\rfloor+A\lfloor\log_2 t\rfloor\ge t
$$

for all sufficiently large $t$ (`cyclic_words`).

## Finite prefixes and few templates

On a shortcut prefix exclude returns of gap at most $P$ within times $0$ through $t$. In the ordinary version exclude returns of gap at most $2P$ through time $t+1$. Let $x\le2^N$.

* `budget` and `raw_prefix` allow the joint size condition $(N+2P+1)^{b+1}\le Wt^b$ for any fixed $W$. The same eventual lower bound on $n$ holds.
* `sharp_templates` says that for at most $r$ segments, and for each fixed positive integer $d$, there exists $G=G(d,r)$ with $dt\le(d+1)N+G(P+1)$. For the ordinary map `raw_sharp` gives twice the right-hand side. The ordinary result accounts for a possible unfinished halving at the boundary.

The constants furnished by the Subspace Theorem are existential. The estimates give no numerical cutoff for a cycle search.

## Proof guide

1. [Pieces](Pieces.lean) and [Parity](Parity.lean) encode a segment of an actual shortcut trajectory from $x$ to $y$ in $s$ steps by
   $$2^s(dy+c)=3^k(dx+c),\qquad dx+c\ne0.$$
   For complete repetitions the coefficients are controlled by the period of one copy. An incomplete last copy costs at most one more piece. The absence of a short return excludes a stationary template when the affine encoding is used.
2. [Window](Window.lean) composes at most $r$ pieces with coefficient sizes at most $2^L$. Clearing denominators leaves a positive leading term and at most $2r$ signed errors. The errors have the form $2^i3^j\delta$ with $|\delta|\le 2^{rL}$. When the boundaries are high the leading term strictly exceeds the total absolute error.
3. [Adic23](Adic23.lean), [Powers](Powers.lean), [Places23](Places23.lean) and [Evertse](Evertse.lean) turn Evertse’s theorem on sums of $S$-units into a bound on divisibility by $2^s$. We work over the rationals, with places at infinity, 2 and 3, and select only the place at 2 for the sum. A minimal subsum retains the leading term and has no nonempty zero subsum. The special arithmetic input is derived in Lean.
4. [Grouping](Grouping.lean) treats low boundaries separately and obtains $s\le11N+G_r(L+1)$ for a window of at most $r$ pieces. The coefficient of $N$ is independent of $r$. Grouping into successively larger fixed windows gives the bounds in [Threshold](Threshold.lean). [Landing](Landing.lean) and [Sharp](Sharp.lean) refine the final drop and vary the exponent in the arithmetic input to give the leading coefficient $1+1/d$.
5. [CycleSize](CycleSize.lean) uses the elementary lower bound on $|t\log 2-k\log 3|$ from EvanOman’s formal proof to bound the least input of a shortcut cycle by $10^{1300}t^{601}$. [Rotate](Rotate.lean) changes the origin at a cost of at most one segment. [TilingBounds](TilingBounds.lean) and [Valleys](Valleys.lean) apply the prefix estimates. [Clock](Clock.lean), [RawTiles](RawTiles.lean), [OrdinaryBounds](OrdinaryBounds.lean) and [RawComplexity](RawComplexity.lean) translate between the two clocks.
6. [Climb](Climb.lean) follows $x+1$, multiplied exactly by $3/2$ on odd inputs and by at most $2/3$ on positive even inputs. At a cut, each valley can be charged to an even input before the cut or an odd input after it, up to a boundary term. [Peaks](Peaks.lean) absorbs every fixed polynomial by this loss. [Factors](Factors.lean) converts the peak bound into distinct parity words using the affine formula and coprimality.

## Verification

Use Frontier at `d804db3611549231fc27028f56ed708970a92204` with Lean 4.33.1 and the [parent sources](../). Run these commands from the repository root after following [the setup instructions](../../../../AGENTS.md).

```sh
(cd lean && lake build FormalConjectures.Wikipedia.CollatzConjecture)
python3 research/calculations/collatz/complexity/replay.py
```

The script fetches [Subspace-Theorems at a pinned commit](https://github.com/rwst/Subspace-Theorems/tree/09835cb23557ae5ae0cf55a9c4ab9055f5d60338), applies the [compatibility patch](lean-4.33.1.patch), verifies [148 file digests](subspace-sources.sha256) and compiles the resulting dependencies and local proofs in a temporary directory. Set `SUBSPACE_REPO` to an absolute path to a local Git clone containing that commit for offline use. `FRONTIER_ROOT` can select a separate prepared Frontier checkout. `LEAN_JOB` optionally selects a command wrapper to serialize the builds.

The [recorded checks](checked.txt) cover a strict rebuild of the local proof modules against the compiled dependencies. The script also rebuilds the third-party modules from source. In particular, the only axioms permitted in the endpoint reports are `propext`, `Classical.choice` and `Quot.sound`. There is no Frontier proof verdict on convergence.

## Sources

The local-minimum argument was motivated by [Ryan Kalfus’ writeup](https://github.com/ryankalfus/collatz-cycles-and-falling-times/tree/main/cycles) on a generalization of a result of Brox. The template viewpoint was motivated by [Ethan Walker’s work on periodic trajectories and bounded deviations](https://github.com/notethanwalker/collatz-prefix-papers). We thank the authors of the pinned formal libraries. See [licenses and modifications](THIRD_PARTY_NOTICES.md). No priority claim is intended. OpenAI GPT-6 with subagents used Lean, Mathlib, Frontier, Bun, Python, Git and shell tools.
