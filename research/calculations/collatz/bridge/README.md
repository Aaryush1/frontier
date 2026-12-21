# Comparing Collatz trajectories at different scales

Fix a threshold $M$ and any test $f:\mathbb N\to[0,1]$ such that $f(x)=f(Tx)$ for $x>M$, with $T$ the shortcut map. One example is the indicator that the first visit to $[0,M]$ lands in a specified subset. Assign zero to a trajectory that never visits. The theorem permits any choice of the subset, including choices that vary with the scale.

The prefix mean $D_f(X)=X^{-1}\sum_{0\le i<X} f(i)$ has the following uniform continuity property. For every $\varepsilon>0$, for all sufficiently large integers $Q$, for every $M\le 2^{Q^4}$ and every such test,

$$
  |D_f(X)-D_f(Y)|\le\varepsilon
  \quad\text{whenever}\quad
  2^{8Q^4}\le Y\le X\le 2^{Q^3+1}Y .
$$

See `uniform_stability` in [UniformWindow.lean](UniformWindow.lean). This controls a growing range of ratios. Convergence for samples separated by arbitrary ratios needs an additional argument. The full Collatz conjecture remains open.

## Quantitative merger estimate

For $B\ge0$ and $0\le n\le r$, sample $i,u,v$ independently and uniformly from the integers in $[B,B+2^r)$, $[0,2^a)$, $[0,3^b)$ respectively. Put $x=2^ai+u$, $y=3^bi+v$. Let $q_j(x)$ count the odd departures during the first $j$ shortcut steps. With $C$ denoting the ordinary map, all three identities

$$
  T^{a+n}x=T^ny,\qquad q_{a+n}(x)=b+q_n(y),\qquad
  C^{a+b+2n}x=C^{2n}y
$$

hold simultaneously except on a fraction at most

$$
 K\,\frac{\sqrt a+|a-2b|+\sqrt{2b+1}}{\sqrt{n+1}}
$$

for an absolute $K$. See [MeanCost.lean](MeanCost.lean) and [ScaleMismatch.lean](ScaleMismatch.lean). The exact count of exceptions to at least one of the first two equalities is `total`. The last follows from those two by waiting for the same number of extra ordinary steps after the meeting.

## Proof

* The shortcut affine identity writes $T^ax$ as $3^{q_a(u)}i+T^au$, with $T^au<3^{q_a(u)}$. For fixed $u,v$ compare this progression and $3^bi+v$ by the [walk for simultaneous mergers](../twins/README.md). Its initial height is $|q_a(u)-b|$ and its offset divided by the higher power of three is at most $3^{\min(q_a(u),b)}\le 2^{2b}$. See [ScaleLink.lean](ScaleLink.lean).
* The average height is at most $\sqrt a+|a-2b|$ by the second moment in [ScaleVariance.lean](ScaleVariance.lean). This gives the merger bound. If $i>2^n M$, both trajectories stay above $M$ until the comparison. For arbitrary prefix lengths, charge the low indices and an incomplete final block separately. See [Events.lean](Events.lean), [BlockMean.lean](BlockMean.lean) and [PrefixScale.lean](PrefixScale.lean).
* At $a=2b$ the sample ratio is $(4/3)^b$. To approximate intermediate ratios, use a fixed auxiliary ratio $2^u/3^v$ just above one. Such ratios exist by compactness and the impossibility of $2^u=3^v$ for $v>0$. Only boundedly many extra powers are needed for any fixed precision, so $|a-2b|$ stays bounded. See [SmallRatio.lean](SmallRatio.lean) and [Grid.lean](Grid.lean).
* Take $n=Q^4$. With $a,b=O(Q^3)$ the merger error is $O(Q^{-1/2})$. The finite endpoint corrections are proved in [RoundScale.lean](RoundScale.lean) and [WindowRate.lean](WindowRate.lean).

## Verification

From a Frontier checkout with the pinned Lean toolchain and Mathlib dependencies, run `python3 research/calculations/collatz/bridge/replay.py`. The script rebuilds the two core modules, 16 [pair modules](../twins/), and the files here in a clean temporary directory. It rejects warnings and checks the axiom reports against the standard Lean trio. See [checked.txt](checked.txt). This is a direct Lean replay of partial results. Frontier's proof checker targets the full conjecture or its negation.
