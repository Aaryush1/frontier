# Frankl’s union-closed sets conjecture

**Lean-checked partial results.** A finite family of sets is union-closed if the union of any two members belongs to the family. Frankl asks whether some element occurs in at least half the members, excluding the singleton family consisting of the empty set. We use the [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean) and its nonempty ambient type. The unrestricted question remains open in this work.

## A lower bound at every family size

For any such family containing a nonempty set, **some element occurs in strictly more than 40.05% of its members**. The same bound holds for a probability distribution on the sets with weights increasing under inclusion. The [proof and certificate](entropy-bound/entropy/port/README.md) adapt Luke Ivers’ Lean proof of 40.02%, based on the method of Yaoran Yang and Yutong Zhang. See the [Lean axiom reports](entropy-bound/entropy/port/evidence/axioms.log) and [integer checks](entropy-bound/entropy/port/evidence/check_certificate.log). Long Mathematics reports a stronger [general bound of 40.168055558%](https://hexagonmath.org/2612.01607v1) and [larger finite cases](https://github.com/long-mathematics/frankl-union-closed-sets). No record claim is intended.

The [bounded-size estimates](entropy-bound/entropy/port/README.md#bounded-size-estimates-from-constrained-entropy-maximization) give 67 stronger guarantees using constrained entropy maximization. Some are listed below. Count the empty set once when applying the size limit. The frequencies refer to the original family containing a nonempty member.

| Size at most | Some element occurs in more than |
| ---: | ---: |
| 160 | 44% |
| 530 | 43.5% |
| 3,000 | 43% |
| 51,000 | 42.5% |
| 7,500,000 | 42% |
| $1.1 \times 10^{11}$ | 41.5% |
| $4.4 \times 10^{20}$ | 41% |
| $8.4 \times 10^{55}$ | 40.5% |
| $3.5 \times 10^{71}$ | 40.421% |

When $L=\log m\ge 100$ using natural logarithms, [MarginRate.lean](entropy-bound/entropy/port/MarginRate.lean) gives a strict lower bound of $c+[c(g(c)-c)/(1-c)]\log(L)/L$ with $c=0.4005$ and $g(x)=(12x-5x^2)/7$. The coefficient of $\log(L)/L$ is approximately $0.11457$. The [Long Mathematics research log](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/ongoing.md) also describes drafts of other bounds using different calculations, including [40.420516155% at all sizes](https://github.com/long-mathematics/frankl-union-closed-sets/tree/main/research/frequency/core-margin).

## How many points have high frequency

The [spectrum bound](threshold/README.md) constrains a possible counterexample. Let $k\ge 1$ be an integer. If $m\ge 2^{18k^2+17k}$ and no point occurs in more than half the sets, **more than $k$ distinct maximal membership columns each cover strictly more than $3/8$ of the sets**. The proof also gives conditional bounds on the number of patterns those columns realize and constructs Boolean cubes inside single fibers.

## The half-frequency threshold

* **A small member at join breadth three.** Suppose no four members each have a point missing from the other three. Then the presence of just one nonempty member of size at most five [suffices for the half bound](balance/README.md). With the analogous restriction on three members and at least one nonempty member, some point occurs in at least two thirds of the nonempty members. The family $\{\{x\},\{y\},\{x,y\}\}$ attains this bound.
* **Pairs at a pivot.** For a point $x$, take the nonempty rows missing $x$. Suppose the smallest transversals of those rows have size two. The [graph of these pairs](link/README.md) gives the half bound at join breadth at most three if it is a disjoint union of stars or a complete bipartite graph $K_{2,n}$. [Two more cases](dense/README.md) arise when a clique with at least three vertices meets every edge, or when the graph on $n$ nonisolated vertices has independence number $a$ and $\lfloor n/a\rfloor(n-2a)\ge\binom{a+3}4$. [A two-point cover of the graph](cover-two/README.md) also suffices. The two points need only meet every edge between them. Neither the row sizes nor the number of pairs are bounded.
* **Two triples.** Take two distinct three-element members and let $U$ be their union. If no four-point subset of $U$ has all four singleton traces, [some point in $U$ occurs in at least half the family](pair/README.md).
* **Two small transversals.** Suppose two groups of at most three points each meet every nonempty member. If their union contains a nonempty member, [Lean proves the half-frequency bound](covers/README.md). The groups may overlap. At join breadth at most three, any counterexample with a nonempty member must admit three pairwise disjoint transversals of size three.
* **No shattered triple above any nonempty member.** For each nonempty member, restrict to its supersets in the family. Suppose that on every triple of points at most seven of the eight membership patterns occur in each such restriction. The [two-column theorem](anchor/README.md) gives two distinct active points with combined frequency at least the family size whenever two points are active. In particular one occurs in at least half. The condition permits the full family to shatter a triple.
* **Up to 54 sets**, with no bound on the number of elements. The [extended counting argument](FiftyFour.md) proves `FranklTrace.union_closed_54`.
* **Up to nine distinct nonempty columns** in the membership table, with no bound on the number of sets. See the [proof](Nine.md) of `FranklTrace.union_closed_nine`. It implies the result for at most nine ground points.
* **Up to eight distinct maximal columns.** The [proof for eight](eight/README.md) extends the [seven-column entropy proof](seven/README.md) with signed quadratic forms and three integer certificates. It allows any number of subordinate columns. More generally, if one can designate eight points such that every active point always occurs with at least one fixed point on the list, a point occurs in at least half the sets.
* **Many rows compared with maximal columns.** Let $r$ count the distinct nonempty columns maximal under inclusion, allowing any number of other columns. The [dimension bound](dimension/README.md) proves the half threshold when $m>(1+\sum_{j=3}^r\binom{r}{j})^r$ and locates a witness in a maximal column. It also proves $m\le 2^{r^2}$ whenever all frequencies are at most half. The [sharper projection bound](kernel/README.md) gives $\log_2 m\le r+1+[(1-\varphi/2)(r+1)+(1+\sqrt{r+1})/2]r$, where $\varphi$ is the golden ratio. The leading quadratic coefficient is about $0.191$.
* **Subquadratic growth is equivalent to Frankl.** The [amplification construction](quadratic/README.md) shows that a single strict counterexample would give counterexamples with arbitrarily large $r$ and $\log_2 m \ge c r^2$ for a fixed $c>0$. Thus, even allowing an arbitrary threshold on $r$, a uniform little-o improvement on the exponent for strict counterexamples would prove the unrestricted conjecture. The construction uses a binary incidence design and Cartesian products of the two parts of a counterexample split by a single point. The [amplified version](pointcost/README.md) proves another equivalence. In a hypothetical strict counterexample with frequencies bounded away from half except at $h$ maximal columns, a linear bound on $\log_2 m$ in terms of $r$ would suffice even if its intercept depends on $h$ and the minimum gap. The slope may depend only on the gap for the ordinary columns.
* **The 50-set case** is an intermediate step. [FranklDensity.lean](FranklDensity.lean) proves `FranklTrace.family_card`, matching the exact type of the known 50-member variant in Formal Conjectures. The [counting proof](Fifty.md) uses separating families, entropy and a separate analysis of a three-element row.
* **Few or sparsely overlapping generators.** A set of $g$ members generates the family if every nonempty member is a union of some of them. The conclusion holds when $g\le 8$, when $2^g$ is at most four times the family size, or when each point occurs in at most two generators. These are three separate tests. [The generator proof](Graph.md) uses a directed graph and two injections. The [extension to eight](GraphProfiles.md) uses projections of disjoint blocks and also gives the half threshold when there are more than $2^{g-5}$ distinct nonempty incidence columns.
* **Generation by triples.** The [three-point theorem](GraphTriples.md) covers every family generated by members of size at most three, with no restriction on their intersections. More generally the [local transversal criterion](GraphTransversal.md) compares the maximum size of a generator with how many other points are needed to meet all generators through any given point.
* **Incidence counts inside generators.** The [weighted criterion](moment/GraphMoment.md) applies to generators of any size. For example, with at most five points per generator, at most two generators through each triple and at least nine through each active point suffice. Separate computer-assisted proofs lower nine to [eight](eightfold/EIGHT.md), [seven](seven-profile/SEVEN.md) and [six](six-profile/SIX.md). These last three refinements use integer certificates and mathematical arguments outside Lean.
* **Generators of size at most four with arbitrary overlap.** [The Lean proof](four/README.md) allows any number of generators, in any ambient type. It combines local counting arguments and integer certificates. The final theorem is [FranklFour.four_generator_half](four/Four.lean).
* **Generators of size at most five and at most five per point.** [The Lean proof](five/saturation/FORMAL.md) allows arbitrary intersections within these two bounds. It extends the [four generators per point proof](five/FORMAL.md) with 127 Lean modules and checks the finite certificates in the kernel. The final theorem is [FranklSquare.five_five_half](five/saturation/lean/SquareFinal.lean).
* **Generators rarely covered by the others.** The [coverage theorem](GraphCover.md) proves the half bound if, for each generator, the union of a uniformly chosen subcollection of the others contains it with probability at most 1/600. It has no size or multiplicity restriction. Two [related](GraphUniform.md) [results](GraphPredict.md) cover uniform linear systems with multiplicity at most four and at most one private point per generator, and linear systems of multiplicity at most four with all generator sizes at least 48.
* **Generators of size at most seven with pairwise intersections of size at most one.** The half threshold holds without a bound on the number of generators containing any point. The proof extends the [four-point case](GraphQuartic.md) to [five](GraphQuintic.md), [six](GraphSix.md) and [seven](GraphSeven.md).
* **Three generators per point.** If each point occurs in at most three generators, the half threshold holds when each pair of generators has at most one common point. The [linear case](GraphLinear.md) extends to [larger intersections](GraphResidual.md) whenever each pair overlaps in at most half the size of each generator in the pair and every three have at most one common point. The last condition follows from having distinct columns. The [weighted extension](overlap/README.md) allows overlaps up to two thirds if at least two points lie outside any overlap larger than half. It also permits arbitrarily large proportional overlaps in several cases. For instance a single point outside the overlap occurring in at most two generators suffices for that ordered pair. An independent [pair calculation](twins/README.md) additionally allows two generators differing by one point in each direction, regardless of the size of their overlap or the multiplicities of the two exceptional points within the same bound of three. The tests can be applied after identifying repeated columns. A [separate necessary condition](GraphCore.md) restricts how the generators avoiding any one point can intersect in a counterexample.
* **A test with incidence weights.** Choose nonnegative integer weights for appearances of points in generators. The [weighted test](GraphWeights.md) gives a sufficient condition for half frequency using only these weights and generator intersections. It has no fixed bound on how many generators contain a point.
* **Disjoint sets and fractional packings.** Adjoin the empty set if necessary and write $m$ for the resulting family size. If there are $k\ge 1$ disjoint nonempty members and $m\le 2^{k+1}$, some element occurs in at least half of the original members. More generally, the disjoint members can be replaced by a fractional packing of weight at least $k$. A fractional packing assigns nonnegative weights to nonempty members so that the weights at every element sum to at most one. [The packing proof](Packings.md) also gives a $3\cdot2^k$ cutoff when the total weight strictly exceeds $k$.
* **Monotone weights.** [Equivalent.lean](Equivalent.lean) proves that the universal conjecture is equivalent to the corresponding half-of-total-weight conclusion for families with nonnegative real weights increasing under inclusion. The [proof](Weights.md) converts a weighted counterexample into an ordinary one by using many copies of the family and adding fresh elements.

## Five generators per point, each of size at most five

[A mathematical argument with an integer scan](five/FIVEFIVE.md) extends the size-five case to multiplicity five. The [independent calculation](five/verify5.log) covered 1,521,204 combinations, with 651 ties and no violations. The [formal proof](five/saturation/FORMAL.md) verifies the same conclusion independently of that scan.

## Equality and the full conjecture

[FranklEquality.lean](FranklEquality.lean) proves that the full Frankl conjecture **is equivalent** to the conjecture that every nonempty union-closed family with maximum frequency exactly half has a power-of-two number of sets. See the [proof and attribution](Equality.md) and `FranklTight.frontier_equivalence` for the two Frontier statements written out explicitly.

Under the universal Frankl assumption, the proof also establishes the full equality classification. After dropping unused points and identifying identical columns, every subset occurs. The argument uses a finite product with one blank label and an upper bound on pair counts.

[Unique.lean](Unique.lean) proves `FranklTight.frankl_iff_unique`. The following question is equivalent to the full conjecture, when both are quantified over all nonempty ground types.

> Can a union-closed family with more than two sets have exactly one element that occurs half the time, with all other elements occurring strictly less often?

Frankl holds if and only if the answer is no.

* From any counterexample, first make its size odd by toggling the empty set if needed. The strict minority gap at even size makes this safe. Form two copies of each set, adding a fresh point to just the second copy. The fresh point is the only point of half frequency. [Double.lean](Double.lean) proves this construction and shows that the general power-of-two conjecture for equality cases implies Frankl. The doubled size exceeds two and is congruent to two modulo four.
* Conversely, assume Frankl. Given a family as in the question with the unique point $i$, apply Frankl to the half of the family avoiding $i$. It supplies another point $j$. Since $j$ is below half on the whole family, more sets containing $j$ avoid $i$ than contain it. Increase the weight of every set containing $j$ by one, starting from uniform integer weight twice the family size plus one. This makes $i$ a strict minority while all other points stay below half. The weights increase under inclusion, so the [weighted equivalence](Weights.md) rules this out.

At the opposite extreme, suppose **every** active point occurs in exactly half the rows, and every pair of active points differs in some row. [The divisibility theorem](Divisibility.md) proves that Frankl is equivalent to asking whether every such union-closed family of more than two rows has size divisible by four. The [Lean proof](FranklDivisibility.lean) constructs a counterexample to divisibility from any strict Frankl counterexample.

The [prescribed-size theorem](Spectrum.md) goes further. If Frankl fails, **every sufficiently large even size** occurs with all active points at exactly half and all their columns distinct. Thus it would suffice to exclude such families on any unbounded sequence of even sizes. [FranklSpectrum.lean](FranklSpectrum.lean) also constructs separating counterexamples with all active frequencies equal and uniformly below half at every sufficiently large size, even or odd, under the same assumption.

The unrestricted Frankl statement and the equality questions remain open in this work.

## A minimal family where some frequencies fall short

[The descent argument](descent/README.md) starts with the negation of the pinned conjecture and passes to a family no larger than the original, on the same ground type. Each point occurs at most half the time and at least one used point occurs less often. In a smallest such family, every used point occurs at least nine times. For a least frequent used point with $p$ occurrences, a second point appears together with it in $b$ rows where $4\le b<p/2$ and $p-b\le2^{b-1}$. The [replay](descent/replay.sh) checks 30 axiom reports.

The [two-column calculation](star/README.md) works directly in any strict counterexample. Take a most frequent point and then a most frequent point among points used outside its incidence column. The two points must occur together at least six times. The proof bounds how many members can omit both and rules out a least common row. See [the formal proof](star/FranklStar.lean).

## Counting distinct patterns

In a table of sets versus elements, two elements have the same column if they occur in exactly the same sets. Write $d$ for the number of distinct nonempty columns and $m$ for the number of sets after adjoining the empty set. Thus $m-1$ counts the nonempty members. All the half-frequency conclusions concern the original family.

[FranklDensity.lean](FranklDensity.lean) proves the following sufficient conditions. Each row is an independent test.

| Condition | Lean theorem in `FranklTrace` |
|---|---|
| $m-1 \le 4d$ | `union_closed_four` |
| $m-1 \le 4h$, where $h$ counts proper members of the augmented family that contain strictly more than half its members as subsets | `union_closed_many_heavy` |
| $m\ge1000$ and $2(m-1)\le9d$, or $m\ge10^9$ and $m-1\le5d$ | `union_closed_of_density` |

For example, 80 nonempty sets with at least 20 different nonempty membership patterns pass the first test. Copying an element with the same pattern leaves the test unchanged.

### Why the factor four appears

Suppose every column is strictly below half. Adjoin the empty set and retain a representative of each nonempty pattern. Remove the union and, for each element $x$, the largest member $K_x$ missing $x$. These $d+1$ rows are distinct. For each column $i$, take a maximal column $y$ containing it. The removed rows contain $y$ in every case except $K_y$. Hence each column occurs in at most $(m-1)/2-d$ remaining rows.

A pair of remaining rows still has its union in the augmented family. Sample from the remaining rows with $w$ extra copies of the empty set, and put $b=m-d-1+w$. A weighted version of the independent-union entropy bound gives the following necessary inequality for a counterexample, with $\varphi=(1+\sqrt5)/2$.

$$
\varphi(m-1+2w)\bigl(b\log b-(w+1)\log(w+1)\bigr)\le 2b^2\log m.
$$

The proof with $w=3$ uses logarithm tangents and polynomial inequalities to contradict $m-1\le4d$. The $w=0$ estimate also yields

$$
\frac{d}{m-1}\le 1-\frac{\varphi}{2}+\frac{\varphi\log3}{2\log m}.
$$

Consequently, along any sequence of counterexamples of increasing size, the resulting lower bound for the limit inferior for the number of nonempty rows per distinct nonzero column is $2/(2-\varphi)\approx5.236$. The proof for $h$ encodes a row $s$ by all the counted rows $r$ for which $s$ is not a subset of $r$. This preserves unions. The rows $K_x$ distinguish every pair of different inputs in a hypothetical counterexample.

### Stronger counts from the 40.05% bound

The separate [entropy calculation](entropy-bound/entropy/port/README.md#results) strengthens the lower bound for the limit inferior to $1199/199$ (about $6.0251$). In particular, it proves Frankl when $m\ge 10^4$ and $m-1\le 5d$, and when $m\ge 10^{134}$ and $m-1\le 6d$. The conclusion applies to the original family.

## Other checked results

* [Transversal.lean](Transversal.lean) proves `FranklQuant.abundant_in_least`. If a smallest set $U$ meeting every nonempty member has size $k>0$ and $m<2^k+2\cdot2^{\lfloor k/2\rfloor}-1$, a frequent point can be chosen **inside that particular $U$**. The definition `FranklQuant.threshold` also gives a stronger bound for $k\ge65536$. The proof counts how a repeated intersection with $U$ forces other repeated intersections.
* [FranklCompression.lean](FranklCompression.lean) proves a local test via rising maps and polynomial interpolation. For a nonempty set $J$ of coordinates, let $b$ be the number of distinct rows outside $J$, $k$ an upper bound on the size of subsets of $J$ shattered by the family, and $a$ the original family size. A shattered subset has every possible intersection with a member. If $|J|a+2b\binom{t+k+1}{k+1}\le2a(t+1)$ for a nonnegative integer $t$, some element of $J$ occurs in at least half the members. In particular, a family on 30 coordinates with VC dimension at most 5 and at least 33,649 sets satisfies Frankl.
* [FranklQuotient.lean](FranklQuotient.lean) and [Boundary.lean](Boundary.lean) give a reduction from failure to a minimal counterexample. For a least frequent active point $x$, at least five pairs of rows differing only in $x$ survive a specified restriction. If exactly five survive, two distinct other elements have frequency $(N-1)/2$ on the $N$ rows of this counterexample and different incidences on the five lower endpoints.

## Reproduction

Use the Lean environment of Frontier at `d804db3611549231fc27028f56ed708970a92204`, Lean 4.33.1. After the [repository setup](../../../AGENTS.md), run from the repository root.

```sh
(cd lean && lake build FormalConjectures.Wikipedia.UnionClosed)
python3 research/calculations/frankl/replay.py
```

The script builds the top-level Lean files in a fresh temporary directory, checks the printed theorem dependencies against the three standard Lean axioms and tests importing the results together. See [the clean build of all 42 modules and its 110 axiom reports](checked.txt). An existing pinned checkout can be selected with `FRONTIER_ROOT`. The checker for the unrestricted Frontier problem has no proof verdict for these partial results.

The entropy calculation has a [separate replay](entropy-bound/entropy/port/README.md) that fetches pinned sources and builds the full numerical certificate. From the same root run the following commands. The developments are compiled separately.

```sh
export FRONTIER_LEAN="$PWD/lean"
bash research/calculations/frankl/entropy-bound/entropy/port/replay.sh
bash research/calculations/frankl/descent/replay.sh
bash research/calculations/frankl/star/replay.sh
bash research/calculations/frankl/dimension/replay.sh
bash research/calculations/frankl/quadratic/replay.sh
bash research/calculations/frankl/pointcost/replay.sh
bash research/calculations/frankl/seven/replay.sh
bash research/calculations/frankl/eight/replay.sh
bash research/calculations/frankl/kernel/replay.sh
bash research/calculations/frankl/threshold/replay.sh
python3 research/calculations/frankl/four/replay.py
python3 research/calculations/frankl/five/replay.py
python3 research/calculations/frankl/five/saturation/replay.py
python3 research/calculations/frankl/overlap/replay.py
python3 research/calculations/frankl/twins/replay.py
python3 research/calculations/frankl/moment/replay.py
FRONTIER_LEAN="$PWD/lean" bash research/calculations/frankl/link/replay.sh
FRONTIER_LEAN="$PWD/lean" bash research/calculations/frankl/dense/replay.sh
FRONTIER_LEAN="$PWD/lean" bash research/calculations/frankl/cover-two/replay.sh
```

The separation argument draws on the work of Falgas-Ravry. The entropy method follows [Gilmer](https://arxiv.org/abs/2211.09055), [Sawin](https://arxiv.org/abs/2211.11504), Chase and Lovett, Boppana and others. OpenAI GPT-6 and subagents developed the Lean proofs and investigated the bounds using Lean, Mathlib, Frontier, Bun, Python, NumPy, SciPy and shell tools. No claim of literature priority is intended.
