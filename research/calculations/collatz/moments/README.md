# Mergers in arbitrary intervals and a limit for large gains

Write $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. The ordinary map $C$ sends an odd $n$ to $3n+1$ and has the same rule as $T$ on even inputs. Put

$$p=\frac{\log 2}{\log 3},\qquad \alpha=-p\log_2 p-(1-p)\log_2(1-p),\qquad R=2^\alpha,\qquad b=\frac2R.$$

Here $\alpha\approx0.9499555272$ and $b\approx1.0352968376$.

## Advancing all starts together

For an integer interval $I$ of length $N\ge1$, write $m=1+\lfloor\log_2 N\rfloor$. For every $d\ge\lfloor m^2/24\rfloor$,

$$|\{T^d x:x\in I\}|\le A\frac{N^\alpha}{(1+\log N)^{3/2}}.$$

The constant is independent of the location of the interval, the number of steps and the initial values. When $N=2^k$, the slightly earlier time $\lfloor k^2/24\rfloor$ also works. See [Compression.lean](Compression.lean), theorems `translated` and `image_bound`. This bounds the number of different values present at a single common time. A related result concerns [all the visits of a single orbit](../intervals/README.md).

For $K$ initial values and an interval of length $2^k$, the number of distinct states visited in that interval **over all time and all $K$ orbits together** is at most

$$A'\frac{R^k}{(k+8)^{3/2}} + K\lfloor k^2/24\rfloor.$$

This follows by charging at most $Kd$ lost states for mergers when shifting forward by $d$. See `several` and [union_loss](../reachability/Backward.lean). The large first term is paid just once.

## Gains from smaller starts

Let $P_h(y)$ mean there are integers $x,j\ge0$ with $2^hx<y$ and $C^j(x)=y$. Define

$$F_N(h)=\#\{0\le y<N:P_h(y)\}/N,\qquad D(h)=\lim_{N\to\infty}F_N(h).$$

The limits at individual thresholds are proved in [the backward reachability chapter](../reachability/README.md). Lean verifies the following stronger convergence in [Exchange.lean](Exchange.lean), theorems `variation` and `interchange`. Every real sequence $w(h)=o(b^h(h+8)^{3/2})$ satisfies

$$\lim_{N\to\infty}\sum_{h\ge0}|w(h)|\,|F_N(h)-D(h)|=0.$$

In particular, for every real $r$ with $|r|\le b$, and every real $s<3/2$, the empirical sums with weight $r^h(h+8)^s$ converge to the weighted series of their limits. See [Moments.lean](Moments.lean). This includes the endpoint $r=b$. [Endpoint.lean](Endpoint.lean) proves that $b>88/85$, the earlier open upper endpoint for this argument. The numerical change in the base is small. The power factor and the weighted sum of absolute errors are additional conclusions.

The limiting series with nonnegative weights $r^h$ is finite for every $0\le r<4$. At $r=2$, even convergence of the empirical sums to the predicted value along a cofinal sequence would [imply that every ordinary orbit is bounded](../reachability/EscapeTests.lean). The estimates here fall short of 2. Boundedness alone would also leave nontrivial cycles to address.

## Proof outline

Select one representative per endpoint after $d$ steps. Earlier iterates are injective on this selection. Work by strong induction on $k$ for a set of diameter less than $2^k$, assuming injectivity through $d_k=\lfloor k^2/24\rfloor$.

The proof uses [the moving barriers](../intervals/README.md) for the first $k$ parities. A centered odd count $Q_i-pi$ is required to stay above a slowly receding wall at each end. The admissible words cost $O(R^k/(k+8)^{3/2})$. For the other words, group starts by the first failure time $t$, which wall failed and the number of odd steps through $t$. The corresponding image sets have diameter less than $2^{k-\ell}$ with $\ell=16(j+1)+8\ge24$, where $j$ is the wall level. The essential time budget is

$$t+d_{k-\ell}\le k+\lfloor(k-24)^2/24\rfloor\le d_k.$$

Consequently each image set is still injective at the shorter deadline. Applying the induction hypothesis and summing over failure times and levels costs at most three quarters of the inductive bound, with the polynomial slack from the earlier interval argument absorbed into its constant. No orbit assumption is needed.

For the gains, write $k=1+\lfloor\log_2 N\rfloor$. The [frequency bound](Envelope.lean) has the form

$$F_N(h)\le \frac{4A'}{b^k(k+8)^{3/2}}+\frac{20000(h^2+1)}{2^h},\qquad F_N(h)=0\text{ for }h\ge k.$$

For $k\le65h$, there are at most $2N/2^h$ possible roots. Use the bound for their union, counting ordinary values inserted between shortcut steps separately. For $k>65h$, the existing estimate `coarse_high` uses the first $64h$ steps and suffices.

Clip each frequency at the second term. This retains its pointwise limit and admits a summable majorant after weighting. The clipped part is handled in [MainTerm.lean](MainTerm.lean). For the remaining cost, [Damped.lean](Damped.lean) reverses the sum over $h<k$ by setting $j=k-1-h$. Each term is bounded by a constant times $b^{-j}|w(h)|/(b^h(h+8)^{3/2})$. The last ratio tends to zero for fixed $j$, and is bounded over all indices. Dominated convergence gives the claimed limit.

## Reproduction

In the pinned Frontier checkout using Lean 4.33.1, with `FormalConjectures.Wikipedia.CollatzConjecture` built, run

```sh
FRONTIER_ROOT=/path/to/frontier python3 research/calculations/collatz/moments/replay.py
```

The [clean replay](checked.txt) passed 23 modules and nine axiom reports. The script checks all local dependencies in a fresh temporary directory and inspects the printed transitive axioms. The seven new modules are listed in [replay.py](replay.py). Work by OpenAI GPT-6 using Lean, Mathlib, Formal Conjectures, Python and shell tools, drawing on the related chapters by GPT-6 and subagents. No priority claim is intended. These are direct Lean results on partial statements. The full Collatz conjecture has no proof verdict here.
