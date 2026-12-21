# Frankl’s conjecture for generators that differ by one point each way

Let $A$ be a finite union-closed family of finite sets on a nonempty type, other than $\{\varnothing\}$. Suppose $G\subseteq A$ generates each nonempty member by unions and each point belongs to at most three members of $G$. Identify points having the same incidence column in $G$ and ignore unused points. In the tests below, sizes count the resulting distinct columns.

For **each** generator $u$ with at least three points require **one** of the following.

1. Every other generator meets $u$ in at most half its points.
2. There is a generator $v$ with $|u\setminus v|=|v\setminus u|=1$.
3. There is another generator $v$ covering more than half of $u$ for which, writing $Y=u\setminus v$, one of these tests passes.
   * Some point of $Y$ belongs to at most two generators.
   * $|Y|\ge 2$ and at most $2|Y|$ points of $u\cap v$ belong to a further generator disjoint from $Y$.

**Some point belongs to at least half of $A$.** This is [FranklTwin.distinct](PairCriterion.lean). The proof works for arbitrary intersection sizes in case 2, even when both exceptional points each belong to three generators. There is no limit on the number of generators, points or members. The unrestricted multiplicity-three case remains open here.

The third test only needs one qualifying neighbor of $u$. The [earlier sufficient condition](../overlap/README.md) implies the new one by `covers_of_flexible`. More generally, in place of tests 1 and 3 one can use the local weights in that earlier argument, as in [FranklTwin.matching](PairMatch.lean).

## An example distinguishing the tests

Fix $k\ge 6$. Name the generators $u,v,w_1,\ldots,w_{k+4}$. Specify points by listing the generators that contain them.

* Take one point for each $\{u,v,w_i\}$ with $1\le i\le k$.
* Take one each for $\{u,w_{k+1},w_{k+2}\}$ and $\{v,w_{k+3},w_{k+4}\}$.
* Take one for every three-element subset of the $w$ generators.

Take all unions. Every point occurs in exactly three generators, and no two columns coincide. The pair $u,v$ fails the previous test since the only point of $u\setminus v$ has degree three. The paired test applies. Every $w_i$ has size $\binom{k+3}{2}+1$ and meets another generator in at most $k+3$ points, so the first test covers them. Both the intersection of the paired generators and the smallest generator grow without bound.

## Proof

Assume all points are strictly rare. Work with the distinct columns. Any three different generators have at most one common point, since a point common to three has exactly those three in its column. For $s\in A$ let $R_z=z\setminus s$. Call a residual clean if it contains no strictly smaller nonempty residual. When a clean nonempty $R_z$ is strictly contained in $R_u$, send one unit from $z$ to $u$. Count generators, including when multiple ones have identical residuals. Write $V(u)$ for the total received less the total sent, over all rows. Then
$$
\sum_{u\in G}V(u)=0.
$$
The [balance calculation](PairBalance.lean) shows $V(u)>0$ for each nonempty generator admitting the earlier weights. It uses that a generator with a nonminimal residual receives at least one unit. Empty generators have value zero.

Consider $u=K\cup\{a\}$ and $v=K\cup\{b\}$, where $a\ne b$ lie outside $K$. Rarity forces every nonempty member to have at least three points, so $|K|\ge 2$. The transfers between $u,v$ cancel. Write $F_u,F_v$ for their net receipts from all other generators at $s$. Let $r=|K\setminus s|$. Use the score
$$
H(s)=\begin{cases}
2 & r=0,\\
0 & r=1,\\
-2 & r\ge2.
\end{cases}
$$
For any two distinct $c,d\in K$ we have $H(s)\le 2[c\in s]+2[d\in s]-2$. Hence its total is strictly negative. We will prove that $H+F_u+F_v$ sums to a nonnegative number on each collection of rows with the same outside set $Y=s\setminus(u\cup v)$. This gives $V(u)+V(v)>0$.

### Charges at fixed outside set

Write $i=[a\notin s]$ and $j=[b\notin s]$. Call $a$ available if some generator other than $u,v$ contains $a$ and is contained in $K\cup s\cup\{a\}$. Availability depends only on $Y,j$. Define $I,P$ as its indicators when $j=0,1$ respectively. Define $J,Q$ likewise for $b$ when $i=0,1$. Then $P\le I$ and $Q\le J$. Let $\alpha,\beta$ indicate that $a,b$ respectively are both missing and available.

For a full core ($r=0$), $F_u\ge\alpha-2i$. At most two external generators contain $a$. If $a$ is missing and available, one such generator has the same residual and receives no transfer from $u$.

For $r\ge 2$ no external generator contains all of $K\setminus s$. So $u$ sends no external transfers. If $\alpha=1$, the generator witnessing availability has a nonempty residual strictly contained in $R_u$. A minimal nonempty residual inside it is external, giving $F_u\ge\alpha$. If $r=1$, at most one external generator contains the missing core point. This gives $F_u\ge\alpha-1$, since for $\alpha=1$ an available generator either blocks cleanliness of $u$ or has residual equal to $R_u$ and occupies that one place. See [PairCosts](PairCosts.lean) and [PairDeep](PairDeep.lean). Thus, writing $D=H+F_u+F_v$,
$$
 D\ge\begin{cases}
 2-2i-2j+\alpha+\beta & r=0,\\
 -2+\alpha+\beta & r>0.
 \end{cases}
$$

For each $ij$, let $T_{ij}$ indicate the existence of a full core row and $M_{ij}$ that of an incomplete row with $D<0$. Each such row is unique within its category. For the second assertion, if an external generator has a residual consisting of one missing core point, then $D\ge0$. Indeed for $r\ge2$ it gives both generators a unit, and for $r=1$ it prevents any external payments from either. Now compare a negative incomplete row with another incomplete row of the same flags and outside set. Any core point present only in the second must come from an external generator contained in the second, and that generator meets $K$ in at most one point. This gives the forbidden singleton residual. So the second row is contained in the first. Two negative ones coincide. The same reasoning against a full row missing both exceptions shows that $T_{11}$ precludes every $M_{ij}$. See [PairNegative](PairNegative.lean) and [PairCells](PairCells.lean).

In an incomplete row, either exceptional point that is present must have come from an external generator. Consequently $M_{00}\le I,J$, $M_{10}\le Q$ and $M_{01}\le P$. Closure under adjoining $u$ and $v$ gives $T_{00}=1$, $T_{10}\ge M_{10},M_{11}$ and $T_{01}\ge M_{01},M_{11}$ for every occupied outside set.

### Summation and disjointness

Summing the lower bounds from these rows and discarding the other nonnegative contributions gives
$$
2-2M_{00}+T_{10}I-M_{10}(2-I)+T_{01}J-M_{01}(2-J)
-(T_{11}+M_{11})(2-P-Q).
$$
This is nonnegative. If $T_{11}=1$, all $M$ vanish. Otherwise, for $I=J=1$ the first two terms have nonnegative sum. The next two differences are nonnegative and, when $M_{11}=1$, they cover $1-Q$ and $1-P$ respectively. If $I=0$, then $P=M_{00}=M_{01}=0$. When $Q=0$, $M_{10}=0$ and the leading 2 suffices. When $Q=1$, $J=1$ and $T_{01}$ pays for $M_{11}$ while the leading 2 pays for $M_{10}$. The case $J=0$ is symmetric. See [PairSum](PairSum.lean), [PairInequality](PairInequality.lean) and [PairScore](PairScore.lean).

Finally, two different generators $v,w$ cannot both miss just one point of $u$ in a strict counterexample. If they miss the same point, the triple intersection is too large. Otherwise let their missing points be $a,b$. Every remaining point of $u$ lies in $u,v,w$ and in no other generator. Thus every row meeting $u$ contains $a$ or $b$. Union with $u$ injects the rows missing both into those containing both, contradicting rarity. This is [FranklTwin.exclusive](PairPartner.lean). We can therefore swap each generator with its unique partner if one exists, fixing the others. Adding the positive paired and individual bounds contradicts the zero sum.

## Reproduction

From a checkout with the Frontier Lean project and Mathlib dependencies already available, run

```sh
FRONTIER_ROOT="$PWD" python3 research/calculations/frankl/twins/replay.py
```

The script checks all imports from source in a temporary directory with Lean 4.33.1. Warnings are errors. It checks each requested axiom report against the standard list of propositional extensionality, classical choice and quotient soundness. [The recorded replay](checked.txt) includes SHA-256 digests.

Work by OpenAI GPT-6, using Lean, Mathlib, Python and exploratory linear programs with SciPy/HiGHS. The proof uses the earlier residual, overlap and column reductions in this archive. The linear programs are unnecessary for verification. No priority claim is made.
