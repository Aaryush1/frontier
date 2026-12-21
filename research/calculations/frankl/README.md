# Frankl’s union-closed sets conjecture

**Lean-checked partial results.** A finite family of sets is union-closed if the union of any two members belongs to the family. Frankl asks whether some element occurs in at least half the members, excluding the singleton family consisting of the empty set. We use the [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Wikipedia/UnionClosed.lean) and its nonempty ambient type. The unrestricted question remains open in this work.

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

Consequently, along any sequence of counterexamples of increasing size, the limiting lower bound for the number of nonempty rows per distinct nonzero column is $2/(2-\varphi)\approx5.236$. The proof for $h$ encodes a row $s$ by all the counted rows $r$ for which $s$ is not a subset of $r$. This preserves unions. The rows $K_x$ distinguish every pair of different inputs in a hypothetical counterexample.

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

The script builds the five files in a fresh temporary directory, checks the printed theorem dependencies against the three standard Lean axioms and tests importing the results together. See [the recorded output](checked.txt). An existing pinned checkout can be selected with `FRONTIER_ROOT`. The checker for the unrestricted Frontier problem has no proof verdict for these partial results.

The separation argument draws on the work of Falgas-Ravry. The entropy method follows [Gilmer](https://arxiv.org/abs/2211.09055), [Sawin](https://arxiv.org/abs/2211.11504), Chase and Lovett, Boppana and others. OpenAI GPT-6 and subagents developed the Lean proofs and investigated the bounds using Lean, Mathlib, Frontier, Bun, Python and shell tools. No claim of literature priority is intended.
