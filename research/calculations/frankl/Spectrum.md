# Which sizes would occur if Frankl failed?

[FranklSpectrum.lean](FranklSpectrum.lean) proves two consequences of **assuming that a strict counterexample exists**. Each family produced is union closed and separating on its active points. All active points have the same degree.

* **Exact half.** For every sufficiently large even $M$, there is a family of $M$ sets in which every active point occurs $M/2$ times. This is `FranklSizes.all_large_even`.
* **A fixed gap below half.** There is a positive integer $c$ such that at every sufficiently large size $M$, odd or even, some such family has every active point in at most $(1-1/c)M/2$ sets. This is `FranklSizes.all_large_gap`.

Consequently Frankl’s conjecture is equivalent to excluding separating all-half families at **arbitrarily large even sizes** (`frankl_iff_unbounded_exclusions`). In the forward direction, the [divisibility theorem](Divisibility.md) excludes sizes $2K$ with odd $K>1$. The converse follows from the first consequence above.

The [Long Mathematics draft on exact regular frequencies](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/tensor/amplification/descent/sizes.md) gives this implication in a more general setting using Peng’s theorem, with stronger control of the number of points. The proof here uses a different size adjustment based on **which coordinates are blank**. It proves all the regularization steps directly in Lean. We make no priority claim.

## A single quantitative statement

A family realizes $(M,K)$ when it has $M$ members, with distinct active columns and exactly $K$ omissions per active point. The main result `FranklSizes.spectrum` says that if Frankl fails, there are fixed integers $m,k_0$ such that for every $k\ge k_0$ and every $M$ satisfying

$$
(2m+1)k \le (m+1)M,
$$

there is a realization of $(M,k+1)$. For exact half take $M=2(k+1)$. For a fixed gap take $c=2(2m+1)$ and $k=\lfloor M/2\rfloor+\lfloor M/c\rfloor$. The extra one in $k+1$ makes rounding harmless even for odd $M$.

### 1. The input and the product

Use the $2K-2$ row output of [the block construction](Divisibility.md) and remove the empty row if present. This leaves a union-closed family $A$ of $m$ nonempty sets with every active degree equal to $d$ and $2d<m$. Let $n$ be the number of active points.

Take $N$ disjoint copies. In each coordinate allow the empty row or a row of $A$. A **support** is the set $S$ of coordinates that are nonempty. The support $S$ contributes exactly $m^{|S|}$ rows. Initially we have $(m+1)^N$ rows.

Retain only the supports in an upward-closed collection invariant under cyclic translation of the coordinates. These two requirements serve different purposes.

* A union can only enlarge either support, so the retained rows are union closed.
* Each coordinate is nonblank in the same number of retained rows. Within each nonblank coordinate the active points have conditional frequency $d/m$. Thus every point of the $Nn$-point ground has the same degree, even before checking which points are still active.

If the retained family has size $P$ and omission count $b$ at each point, then $(m+1)P\le 2mb$. This follows from $P-b\le Pd/m$ and $2d\le m-1$.

### 2. Approach the required number of omissions

Choose $N$ least with $(m+1)^N\ge 2k$. Initially $b\ge k$. Among the allowed support collections with $b\ge k$, take one of minimum cardinality. Delete the whole cyclic orbit of a support of least size. The remaining collection is still invariant and upward closed. By minimality, that deletion would take the omission count below $k$.

The orbit has at most $N$ supports, each contributing at most $m^N$ rows. The family **before** this last deletion therefore satisfies

$$
 k \le b \le k+\delta,\qquad \delta=Nm^N.
$$

This is `FranklSizes.coarse`. It also gives $(m+1)P\le 2m(k+\delta)$.

### 3. Make the largest omission count exactly $k$

Whenever some point is omitted more than $k$ times, choose a smallest row omitting it. Deleting that row preserves union closure. Had it been a union of two surviving rows, both would have been smaller rows omitting the same point.

The sum over all points of the positive excesses above $k$ drops by at least one. The last point acted on still has at least $k$ omissions after the deletion. So at most $w=Nn\delta$ deletions give a family with greatest omission count exactly $k$, and no point has fewer than $k-w$ omissions.

A point with exactly $k$ omissions is active for sufficiently large $k$. Otherwise there are only $k$ rows, each degree is at most $w$, and counting the nonempty rows gives $k\le 1+Nn w$. The parameter choice below rules this out.

### 4. Correct to $(M,k+1)$

The previous step gives an active point of minimum degree and a spread at most $w$. Use `FranklFill.realize` from the [divisibility proof](Divisibility.md). Every clone of that minimum-degree point needs only one new omission. This lets the construction fill any remaining number of rows once there is room for the other blocks and two singletons.

For clarity the proof takes $h=N(4+n+m)$, giving $2(w+1)<2^h$. It is enough to show

$$
  1+Nn w<k,\qquad
  2m\delta+(m+1)\big(2Nn h(w+1)+2\big)\le k.
$$

The second inequality and the bounds on $P$ and $M$ leave the required number of slots for the correction. The sum of the two left sides is bounded by a fixed multiple of $N^4m^N$. As $k$ grows, $N$ tends to infinity and $(m+1)^N<2k(m+1)$. Hence both inequalities hold eventually. This is the only asymptotic comparison needed in the size adjustment.

## Checking

The [joint replay](replay.py) imports [FranklDivisibility.lean](FranklDivisibility.lean) and compiles [FranklSpectrum.lean](FranklSpectrum.lean) with warnings as errors. The [axiom reports](checked.txt) cover the construction and its consequences. The original half-frequency and equality conjectures remain open in this work.
