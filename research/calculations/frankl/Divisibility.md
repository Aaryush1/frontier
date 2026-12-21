# Frankl’s conjecture and divisibility by four

Consider a finite union-closed family with more than two members. Call a point **active** if it occurs at least once. Assume that any two active points differ in some row and that every active point occurs in **exactly half** the rows.

**Must the number of rows be divisible by four?**

[FranklDivisibility.lean](FranklDivisibility.lean) proves that a universal yes to this question is equivalent to Frankl’s conjecture. The theorem is `FranklFill.frankl_iff_mod_four`. Both questions remain open. The restriction on the number of rows excludes the power set of a single point.

The [earlier equality theorem](Equality.md) proves one implication. Under Frankl, these families are power sets on their active points, so their sizes above two are multiples of four. The converse is subtler. Doubling a strict counterexample creates just one point at half. Here we need **every** active point at half, and no repeated columns.

The construction proves a little more. From any strict counterexample we obtain, for the **same odd integer** $K>3$, two separating families with $2K$ and $2K-2$ rows. In each family every active point is missing from exactly $K$ rows. See `FranklFill.regular_from_failure`.

## 1. Reduce the spread of the column counts

Start with $m>1$ rows and degree $d_i<m/2$ at each active point $i$. Use $8m+1$ labels indexed from zero.

* Labels $j<2m$ allow every original row.
* Label $j\ge 2m$ forces the fixed set of active $i$ for which $j<6m-2d_i$.

Thus the labels from $2m$ through $5m$ force the full ground set. Label $8m$ forces the empty set. Summing the frequencies for point $i$ over all single labels gives

$$
2m\frac{d_i}{m}+(4m-2d_i)=4m.
$$

For any subset of positions $D$, permute their labels. Take the union of the forced sets, adjoining a freely chosen original row if any label is flexible. The original family is union closed, so two such choices can be joined at the union of the two position sets.

Use all permutations as separate coordinates of a Cartesian product. A permutation can contribute more than one choice only when its labels meet the flexible prefix and avoid the whole interval $[2m,5m]$. Call such a permutation active for $D$.

For a singleton the number of active permutations is a positive constant $b$. Each gives exactly $m$ choices, hence each singleton product has size $R=m^b$. The products for two distinct singletons are disjoint. Some permutation assigns them the full and empty sets respectively.

### Why every other product is smaller

Adjoin a new position $j$ to a nonempty $D$, fixing $d\in D$. Any permutation gaining activity had all old labels beyond $5m$ and has a flexible label at $j$. Swap $j,d$, then exchange the old label $c$ at $d$ with $c-3m$. This last label lies between $2m+1$ and $5m$ and was absent from the old positions. The new permutation loses activity. Its label at $j$ recovers $c$, so this map is injective.

In passing from a singleton to two positions there is at least one unused loss. Assign label zero to the old position and $2m$ to the new one. Consequently every product with at least two positions has size at most $R-1$. The empty position set gives one row.

### Repeat the construction

Repeat the coordinates $N$ times with the **same** $D$, and take the union over $D$. We do not add points to record $D$. Overlap in the smaller products can only reduce the number of extra rows.

The singleton products supply $(8m+1)R^N$ distinct rows. Every active point of every coordinate occurs exactly $q=4mR^N$ times there. The remaining rows add at most

$$
w=2^{8m+1}(R-1)^N
$$

to each count. The number $n$ of active points is at most a constant times $N$. For large enough $N$ we can choose $h$ of order $N$ with $2(w+1)<2^h$ and

$$
2q+2(n+2)h(w+1)<M,
$$

where $M$ counts the distinct resulting rows. This is `FranklMix.near_counterexample`. The room left by the inequality pays for the correction.

## 2. An exact correction for each point

Let $d$ be the least active degree in the new family. Toggle the empty row if necessary to make $M-d$ even, updating $M$. This preserves degrees and union closure. Put

$$
K=M-d+1,\qquad L=M-2d+2.
$$

Replace each active point $i$ of degree $e_i$ by a disjoint block of clones. All original rows take whole blocks. Each new row is the complement of a nonempty proper subset of one block. Within each block the subsets allowed as omissions will contain all singletons and be closed under taking nonempty subsets.

These conditions have three effects. New rows split a block and hence are distinct from all old ones. A union involving a new row misses a subset of its omissions, so it is present, including the case of the full ground set. The complements of singletons distinguish every pair of clones.

We want each clone of $i$ to be omitted from precisely $t_i=1+e_i-d$ new rows. Then its total number of omissions will be $M-e_i+t_i=K$.

### Realizing a degree with few rows

For $1\le t\le w+1$ take a cyclic group of order $h$. Choose a largest translation-invariant family of nonempty subsets closed under nonempty subsets, containing all singletons and of common degree at most $t$. All nonempty subsets would give degree $2^{h-1}>t$. If the gap to $t$ were at least $h$, adding all translates of a smallest missing subset would preserve the conditions. So the gap $r$ is less than $h$.

Take two disjoint copies. Add the edges of $r$ disjoint perfect matchings across them, using $r$ different offsets. The singletons are present, so these pairs preserve the subset condition. Every point now has degree $t$. All omissions are proper and their number is at most $2ht$ by counting incidences.

### Hitting the total exactly

Reserve one block attaining $d$. Its required degree is one, so any number of singletons at least two will do. The other blocks together cost at most $2nh(w+1)$ rows. The room estimate allows us to fill the rest using the reserved block, with either $L$ or $L-2$ new rows in total.

This yields the claimed sizes $2K$ and $2K-2$. The first is congruent to two modulo four, disproving the universal divisibility statement whenever Frankl fails.

## Sources and checking

The argument is related to [Peng’s regularization theorem](https://hexagonmath.org/pdf/2612.00255v1) and the Long Mathematics drafts on [frequency descent](https://github.com/long-mathematics/frankl-union-closed-sets/tree/main/tensor/amplification/descent) and [prescribed sizes](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/tensor/amplification/descent/sizes.md). The latter describes stronger size control using Peng’s result. This Lean proof constructs its regular families directly, with a permutation count and a minimum-degree block. No priority claim is intended.

The [replay](replay.py) checks the file after [FranklEquality.lean](FranklEquality.lean). See the [parent instructions](README.md) and [dependency reports](checked.txt). The full conjecture has no proof verdict from this equivalence.
