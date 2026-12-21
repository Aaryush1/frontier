# Frankl’s conjecture and its equality case

[FranklEquality.lean](FranklEquality.lean) proves `FranklTight.frontier_equivalence`. It states the following equivalence using both [pinned statements](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean) in full. Each ranges over all nonempty ground types of any one fixed universe.

1. Any finite union-closed family other than the singleton consisting of the empty set has a point occurring in at least half its members.
2. Any such nonempty family in which the greatest point frequency equals one half has cardinality a power of two.

This is a proof of an equivalence. **Both individual statements remain open.** Under the first assertion, `FranklTight.boolean_family` proves a stronger classification. Ignore unused points and group points that always occur together. The members are exactly all unions of whole groups. In particular every subset of a set of distinct active incidence columns occurs as a trace (`full_trace`). For a separating family the result is a full power set (`separating_power`).

The proof adapts the [Long Mathematics frequency descent draft](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/tensor/amplification/descent/README.md), especially sections 1, 2 and 4. We give a finite construction with one blank label and a collision count on pairs. We then isolate the individual incidence classes without first passing to a quotient. We make no priority claim.

## From equality to Frankl

The doubling construction in the attached file starts with a strict counterexample. If it has even size, toggling the empty member makes its size odd while preserving strict rarity. Write $m$ for the resulting odd size, which is at least three. For each member form two copies, one unchanged and the other with one fresh point added. This is union closed. The fresh point occurs exactly half the time, while all others are strictly below half. But $2m$ is greater than two and congruent to two modulo four.

## Why a large trace class costs pairs

For the converse assume the universal half statement. Let $\mathcal A$ be a nonempty union-closed family of $m$ members with no point above half. It must contain the empty member, since adding it otherwise would violate the assertion.

Fix a finite set $S$ of trace points. Put $F(v)=\{x\in\mathcal A:x\cap S=v\cap S\}$. Suppose every occurring trace class has one of two sizes $d<a$, both positive, and the larger classes all omit at least one point of $S$. Let $h$ be the number of **rows** in larger classes and $r_i$ the number of rows missing $i$. The lemma `two_levels` gives

$$
m h \le \sum_{i\in S} r_i^2 .
$$

Here is the construction behind the inequality.

* Give every original row $k$ labels and add one blank label. There are $t=km+1$ labels. A subset $D$ of labels selects the cell of all rows having the trace of the union of the indicated rows. If no original row is indicated, use just the empty row. Unions of a row from cell $D$ and a row from cell $E$ always lie in the cell of $D\cup E$.
* Use all permutations of the labels as coordinates. For each fixed $D$, take the Cartesian product of the cells selected by its permuted copies. Every singleton $D$ has the same product size $R$. At each coordinate the sum of the frequencies of any point across the $t$ singleton products is at most $(t-1)/2$, since averaging over row labels recovers the original marginal and the blank contributes zero.
* For a mixed $D$ choose two distinct labels in it. If the selected cell has size $a$, both labels must miss some $i\in S$. Under uniform relabelling this has probability at most $\sum_i (kr_i+1)kr_i/[t(t-1)]$. The extra one counts the blank. With $b=\log d$ and $L=\log a-\log d$, the average log cell size for this product is at most

$$
 b+L\,\frac{\sum_i(kr_i+1)kr_i}{t(t-1)} .
$$

The corresponding singleton average is $k(mb+hL)/t$. If $mh>\sum_i r_i^2$, choose $k$ large enough that

$$
 kL\left(mh-\sum_i r_i^2\right)>mb+L\sum_i r_i .
$$

Then every mixed product has size strictly less than $R$. The empty tag has size one, also smaller.

* Take $N$ independent copies of each product, with disjoint ground sets, and append the tag $D$ as a set of fresh points to each of its rows. The resulting blocks are disjoint, and their union is union closed. For large finite $N$ all nonsingleton blocks together have fewer than $R^N/2$ members. Each original coordinate has at most $(t-1)R^N/2$ occurrences on the singleton blocks. Each tag point has $R^N$ such occurrences and $t\ge3$. Consequently every point is strictly below half. This contradicts the universal assumption.

The formal proof works through `amplify`, `perm_pair`, `cover_failure` and `trace_bound`. The more general version in `trace_bound` bounds the sum of logarithms of the fiber sizes directly.

## Two applications

**One trace point.** If a used point occurs less than half the time, its zero class has size $r$ with $m/2<r<m$. The inequality gives $mr\le r^2$, a contradiction. Thus every used point occurs exactly half the time.

**Two trace points.** If two balanced columns have negative covariance, their four counts in order $00,01,10,11$ are $v,w,w,v$ with $0<v<m/4<w$. Positivity follows from the empty member. The larger classes contain $2w$ rows, yet the right side of the inequality is $2(m/2)^2$. This is impossible. Thus each family obtained by keeping the rows that omit one used point still has every point at most half as frequent. Its size is exactly half of $m$. Induction gives the power of two.

## Isolating the groups

If point $i$ can occur without $j$, at least half the rows containing $i$ omit $j$. This follows by applying the one-point result in the zero section at $j$ when $j$ is active. If $i$ can also occur without $k$, it can occur without both. Otherwise every row containing $i$ and missing $j$ would contain $k$, using up at least half the rows containing $i$. The rows containing both $i$ and $k$ number at most this half. When $j$ is used, adjoining a row containing $j$ gives a further row containing all three, a contradiction. When $j$ is unused the claim follows immediately.

Apply this observation successively in zero sections. It permits all finitely many exclusions of columns different from the column of $i$. Each incidence class therefore occurs by itself. Closure under unions and the presence of the empty member finish the classification.

## Verification

The attached file imports only `FormalConjectures.Wikipedia.UnionClosed`. It uses the definition of union closure and proves the implications independently of the conjecture declarations. From the pinned Frontier checkout, build that import and check the file with the following commands.

```sh
cd lean
lake build FormalConjectures.Wikipedia.UnionClosed
lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true ../attempts/unionclosed.union-closed/20261221-aaryush1-4f70c2/FranklEquality.lean
```

The direct Lean check exited successfully. All 14 dependency reports list only `propext`, `Classical.choice` and `Quot.sound`. Frontier does not compile attachments for a writeup verdict.
