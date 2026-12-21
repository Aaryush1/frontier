# Frankl with three generators per point and large overlaps

Let $A$ be a finite union-closed family on a nonempty ground type, excluding the family consisting solely of the empty set. Let $G\subseteq A$ generate it, so every point of every row belongs to a generator contained in that row. Suppose each point lies in at most three generators. Identify points with identical membership columns in $G$, and discard unused points. Cardinalities below count the resulting distinct columns.

For an ordered pair of distinct generators $u,v$, write $K=u\cap v$ and $Y=u\setminus v$. Check only the pairs with $|u|\ge3$ and $|K|>|Y|$. For **each** such pair, one of the following two tests suffices.

* Some point of $Y$ occurs in at most two generators.
* $|Y|\ge2$ and at most $2|Y|$ points of $K$ occur in an additional generator disjoint from $Y$.

**Then some point occurs in at least half the rows of the original family.** This is [FranklOverlap.distinct_columns](Canonical.lean). Both the generators and their intersections can have unbounded size. There is no limit on the number of rows, generators or ground points. The case of arbitrary overlaps at multiplicity three remains open here. No priority claim is intended.

In particular the second test passes if $|K|\le 2|u|/3$ and $|Y|\ge2$. The lower bound on $|Y|$ matters when a generator of size three meets another in two points. The first test can cover even $|Y|=1$. Where a large overlap fails both tests, one can still try the more general criterion below.

## Lean statements

All theorem names below are in the namespace $\,\text{FranklOverlap}$.

| Theorem | Scope |
|---|---|
| [weighted_three](BalanceThree.lean) | Every generator of size at least three admits the weights below. |
| [two_thirds](Proportion.lean) | For every large overlap, $|K|\le 2|u|/3$ and $|Y|\ge 2$. |
| [light_exceptions](LightPoint.lean) | The preceding test or a point of $Y$ in at most two generators. |
| [flexible](Trim.lean) | The two tests in the introduction before identifying columns. |
| [distinct_columns](Canonical.lean) | The two tests after identifying columns. |

The middle three rows assume every three distinct generators have at most one common point. This follows from the multiplicity bound after identifying columns. The proof in [Identify.lean](Identify.lean) uses the incidence profile of each point as its new name. Membership in a row is constant on equal profiles by generation. The row map is therefore injective and preserves frequencies. [Canonical.lean](Canonical.lean) verifies the intersection claim because a point in three generators has exactly those three in its profile.

## Local weights

At each generator $u$ of size at least three choose nonnegative integer weights on its points and an integer $b>0$. Different generators may choose different weights and different values of $b$. Write $w$ for weight and $M=w(u)$. The [conditions](Allowance.lean) are

* $M>2b$,
* every nonempty intersection of $u$ with a generator weighs at least $b/2$,
* every intersection with a different generator weighs at most both $M/2$ and $M-2b$,
* the intersection of $u$ with any two further distinct generators weighs at most $b$.

Use unit weights and $b=1$ if every other generator covers at most half of $u$. Otherwise fix a generator $v$ covering more than half. One qualifying $v$ per such $u$ suffices for this argument.

### Building the weights

When $|Y|\ge2$, at most one generator $z$ distinct from $u,v$ contains all of $Y$. The same holds if $Y$ contains a point in at most two generators. If such $z$ exists, remove from $K$ the at most one point belonging to it. Call the remainder $X$. It still has at least $|Y|$ points. Every generator hitting $u$ meets $X$ or $Y$, since a removed point can occur only in $u,v,z$. Every generator other than $u,v$ containing all of $Y$ misses $X$ by construction. See [Opposite.lean](Opposite.lean).

In the second test keep all compulsory points of $X$ that occur in another generator disjoint from $Y$. If necessary shrink $X$ to $2|Y|$ points, retaining these points. This preserves both properties. Put $k=|X|$, $\ell=|Y|$. Give each point of $X$ weight $\ell$ and each point of $Y$ weight $k$, with other weights zero. Take $b=k$. Then $M=2k\ell$, and every generator meeting $u$ receives at least $\ell\ge k/2$ on the intersection. The generator $v$ receives $k\ell$. Any other generator besides $u$ that misses part of $Y$ and differs from $v$ takes at most $\ell+k(\ell-1)\le k\ell$, because it meets $X$ in at most one point. A generator covering $Y$ receives at most $k\ell$ as well. This proves the conditions by $\ell\ge 2$. See [Pricing.lean](Pricing.lean) and [Trim.lean](Trim.lean).

In the first test give unit weight to $X\cup Y$ and add $k-\ell$ to the chosen point of $Y$. Use $b=1$. Now $M=2k$. No triple intersection sees the added weight. The same counting argument bounds any other generator's share by $k$. If $k=1$, then $\ell=1$ and these two points meet every generator hitting $u$. Union with $u$ injects rows avoiding both points into rows containing both, forcing at least half frequency for one of them. See [Outside.lean](Outside.lean).

## Why local weights suffice

Use the injections and residual counts of [the earlier proof](../GraphResidual.md). At a row $s$, let $R=u\setminus s$ and $H=u\cap s$. Call $u$ clean at $s$ if $R$ has no strictly smaller nonempty generator residual, and fresh if it is also the only generator with this residual. Give each dirty generator one unit of debt $D$. Give each clean generator with nonempty residual one unit of credit $C$ for every strictly larger residual containing it. Total credit covers total debt at each row.

Suppose all points occur strictly less than half the time. Nonempty generators have at least three points. At a fixed $u$, weight the three earlier injection counts at each point by its weight in $u$. Their total over rows is strictly below $\sum_s w(R)$ by strict rarity and $M>0$. Subtract $w(R)$ at each row. For a clean generator with nonempty $R$ the resulting balance is $w(H)$, doubled when fresh. A dirty generator loses at most $\max(0,M-2w(H))$. A zero residual contributes zero.

Each credit costs $M-b$. With a positive credit, $w(R)\le M/2$. If $w(R)>b$, there is only one parent, and the generator is fresh since a second covering generator would violate the triple cap. Two parents force freshness by multiplicity three and $w(R)\le b$. These inequalities fund all credits and also leave a reserve $b$ on a clean row with $H$ nonempty and $w(R)>b$. A dirty row can cover its loss from $(M-b)D$ when $H$ is nonempty, and still pays the reserve if $w(H)\ge b$ and $w(R)>b$. A dirty row with $H$ empty needs an extra $b$. See [Credit.lean](Credit.lean) and [LocalCharge.lean](LocalCharge.lean).

To fund that last row, adjoin a generator having a strictly smaller nonempty residual. The trace outside $u$ stays fixed. Keep doing this while the row is dirty and $w(H)<b$. The residual shrinks strictly. Each step adds at most $M-2b$ weight, leaving $w(R)>b$. Thus we reach a row paying the reserve. Deleting $u$ from the resulting row recovers the original input, so no reserve is spent twice. [TwoSteps.lean](TwoSteps.lean) uses a minimum residual size to formalize termination.

Summation gives $\sum_s C < \sum_s D$ at each nonempty generator, contradicting the reverse weak inequality summed in the other order. An empty generator contributes neither credit nor debt. The final statement uses the rational half-frequency formulation of the pinned problem.

## Replay

Run the following from the root of a prepared checkout with the archived research tree. The script compiles the six common modules and all thirteen local modules in a fresh temporary directory and checks the printed theorem dependencies. It uses the pinned Lean toolchain and Mathlib. The [clean rebuild](checked.txt) passed all 19 modules and 16 axiom reports.

```sh
python3 research/calculations/frankl/overlap/replay.py
```

Set `FRONTIER_ROOT` if the prepared Lean project is in a separate checkout. OpenAI GPT-6 developed this proof with the related Frankl work by subagents. Tools included Lean, Mathlib, Frontier, Bun, Python, NumPy and SciPy. The formal proof uses no numerical search results.
