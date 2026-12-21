# An inverse square asymptotic for the density of Collatz targets

For a real ratio $r>1$, count the positive integers $y<N$ hit by a shortcut Collatz path from some input $m$ with $rm<y$. The hitting time may be arbitrarily late. Divide that count by $N$, then let $N$ tend to infinity. The resulting natural density $d(r)$ exists.

**The limit of $r^2 d(r)$ as $r$ tends to infinity exists and is strictly positive.** For the ordinary Collatz map, let $D(r)$ denote the analogous density. For every $r>2$ it exists and equals $[d(r)+d(r/2)]/2$. In Lean we prove

$$\lim_{r\to\infty} r^2 d(r) = \kappa,\qquad
\lim_{r\to\infty} r^2 D(r) = \frac52\kappa,\qquad
\frac{1}{6912} \le \kappa \le \frac{15}{16}.$$

The shortcut upper bound $16 r^2 d(r)\le15$ holds for every real $r>1$. The coefficient $\kappa$ is defined by the proof. No exact numerical value for it is claimed.

These are iterated limits. **The Collatz conjecture remains open.** The [shortest-path chapter](../lengths/README.md) proves a simultaneous limit for $N\ge r^{40}$. Smaller heights near the critical quadratic scale remain a problem. In particular, a single unbounded trajectory could make the empirical moment at the critical moving threshold differ from the sum of the fixed-threshold limits. The [reachability results](../reachability/README.md) give precise statements about that obstruction.

## Where do the marked targets land?

For each fixed $k$, sample the shortcut targets with gain above $r$ and ask for their residues modulo $3^k$. After the height limit and then the gain limit, every such probability exists and is rational. The first two distributions are

| Modulus | Limiting weights in order starting with residue zero |
| --- | --- |
| 3 | $(0,1,4)/5$ |
| 9 | $(0,64,256,0,205,16,0,4,820)/1365$ |

For instance, the limiting proportion at residue $8$ modulo $9$ is $164/273$. This describes the result of selecting high-gain **targets**, with each target counted once.

A complementary result concerns the final $t$ steps of incoming trajectories. Specify a binary residue $0\le a<2^t$ for the state at the beginning of that block, and let $q$ count the odd steps in the resulting word. Among marked targets, the limiting fraction reachable by **some** qualifying path with this final word is

$$\frac{3^q}{4^t}=\left(\frac34\right)^q\left(\frac14\right)^{t-q}.$$

In particular, the incoming final step is odd with limiting weight $3/4$. This statement always takes the height limit first, then the gain limit, with the block length held fixed.

The incoming word is asymptotically unique. For every $\varepsilon>0$ and fixed $t$, once $r$ is large enough, fewer than an $\varepsilon$ fraction of marked targets admit two distinct successful final words of length $t$, for every sufficiently large $N$ depending on $r$. This allows different incoming paths that agree on their final $t$ steps.

One can also specify a binary residue $0\le b<2^u$ for the target itself, determining its next $u$ steps. The limiting fraction of marked targets satisfying both the incoming and outgoing specifications is

$$\frac{3^q}{4^t\,2^u}.$$

Thus each future word keeps its uniform weight independently of the incoming word. The binary labels $a,b$ refer to the residues at the beginnings of the two blocks.

## Lean entry points

All names in the table belong to `CollatzVisits.Scales`.

| File | Statements | Content |
| --- | --- | --- |
| [Submean.lean](Submean.lean) | `maximum_principle`, `mean_converges` | A general convergence criterion for a bounded function controlled by a biased two-point average |
| [Submean.lean](Submean.lean) | `density_step`, `profile_limit` | The predecessor inequality and convergence of the normalized profile |
| [Submean.lean](Submean.lean) | `shortcut_asymptotic`, `ordinary_asymptotic`, `density_ratio` | The dyadic laws and limiting ordinary-to-shortcut ratio $5/2$ |
| [SlopeLaw.lean](SlopeLaw.lean) | `shortcut_law`, `ordinary_law` | The unrestricted target tests and the limits over all real ratios |
| [SlopeLaw.lean](SlopeLaw.lean) | `improved_bound`, `constant_sharp` | The upper constant $15/16$ from two ternary classes |
| [GainAsymptotics.lean](GainAsymptotics.lean) | `ternary_target_law`, `law_recursion`, `rational_law` | Existence, recurrence and rationality for all ternary tests |
| [GainAsymptotics.lean](GainAsymptotics.lean) | `three_law`, `nine_law` | The explicit distributions in the table |
| [GainAsymptotics.lean](GainAsymptotics.lean) | `terminal_density`, `final_block_law` | The density and limiting proportion for each incoming word |
| [GainAsymptotics.lean](GainAsymptotics.lean) | `negligible_ambiguity`, `joint_density`, `two_word_law` | Asymptotic uniqueness and joint frequencies of incoming and future words |

## Proof guide

### From trajectories to slope tests

For the shortcut map $T$, let $q$ count the odd inputs before time $j$. Once the parity word is fixed, the endpoint satisfies

$$2^j T^j(m)=3^q m+E.$$

The affine correction $E$ is nonnegative and strictly positive if the word has an odd letter. Denote by $F_J(r)$ the natural density of targets reachable by a path of at most $J$ steps whose linear multiplier $3^q/2^j$ is at least $r$. This is a finite union of eventual ternary residue classes. Put $F(r)=\sup_J F_J(r)$.

At threshold $r>1$, a multiplier equal to $r$ has a positive correction, so it qualifies for the strict target test. A multiplier below $r$ can attain that test only up to a finite height at each fixed horizon. To control unbounded horizons, restart each witnessing path at its last point below $y/r$. For a witness still longer than $64a$ steps, this root fails a quantitative descent test at time $64a$. The earlier reachability estimate controls the entire union of future visits from these exceptional roots. Once $N$ is sufficiently large, the contribution missed by the finite slope test is at most $263/2^a$. This proves $d(r)=F(r)$.

### A one-sided recurrence suffices

A shortcut target has an even predecessor $2y$ and possibly an odd predecessor $(2y-1)/3$. For each finite ternary test, both parities have the same density. Splitting the predecessor intervals accordingly, and allowing overlaps, gives

$$F(r)\le F(2r)+\tfrac13 F(2r/3),\qquad r>1.$$

With $A(x)=e^{2x}F(e^x)$, $a=\log 2$ and $b=\log(3/2)$, this reads

$$4A(x)\le A(x+a)+3A(x-b).$$

The dyadic estimates bound $A$ on $[0,\infty)$. Monotonicity of $F$ prevents a fast increase in $A$. In particular, if $A$ is below its limiting upper bound by a fixed amount at a large point, it stays below that bound by half as much on a right interval of uniform positive length.

### Why persistent dips are impossible

The inequality $a<3b$ gives a maximum principle. Subtract a small positive multiple of $x-S$ from $A(x)$ for $x\ge S$. Away from $[S,S+b]$ the resulting function lies uniformly below its own supremum by the strict mean drift. Its supremum is therefore controlled by the initial interval. Letting the small multiple tend to zero proves the same bound for $A$ without assuming continuity or attainment of a maximum.

For a tail bound $U$, write the deficit as $U-A(x)$. The mean inequality bounds each neighboring deficit by four times the current one. The ratio $b/a$ is irrational. Integer combinations $nb-ma$ with nonnegative $n,m$ therefore give arbitrarily short positive shifts. The formal proof uses elementary approximation by a nearest integer and distinct prime factors of powers of $2$ and $3$.

Pick one shift shorter than the interval of a putative dip. Repeated use of the deficit inequality propagates a fixed positive deficit across a full interval of length $b$. The loss may be large, but it depends only on the depth of this dip. Taking $U$ sufficiently close to the limiting upper bound and applying the maximum principle gives a strictly smaller bound on the whole later tail, a contradiction. This forces convergence of $A$ and hence the asserted limit.

### The ternary refinement

A path with multiplier above one must contain an odd step. Its endpoint is therefore nonzero modulo three. At a fixed horizon, separate endpoints congruent to one and two. Induction on the horizon gives the respective upper bounds $3/(16r^2)$ and $3/(4r^2)$. A target congruent to one has only the even predecessor, which is congruent to two. For a target congruent to two, the odd predecessor adds at most one third of the density at threshold $2r/3$. When $r\le3/2$, the trivial class bound $1/3$ suffices instead. Adding the two estimates gives $15/(16r^2)$.

### Why the ternary limits are rational

Let $P$ be any Boolean test on residues modulo $3^k$. Define $M_P(r)$ as $r^2$ times the density of targets that satisfy both the gain condition and $P$. Pull the test back along the two branches. On residues, division by two means the unique inverse of doubling. The even pullback is $E(P)(z)=P(z/2)$ and the odd pullback is $O(P)(z)=P((3z+1)/2)$. The second test only needs $k-1$ ternary digits.

At large $r$ the predecessor inequality gives

$$0\le \tfrac14 M_{E(P)}(2r)+\tfrac34 M_{O(P)}(2r/3)-M_P(r)\le\Delta(r).$$

Here $\Delta(r)$ is the same difference for the test that always returns true. The upper bound follows by applying the lower bound to the complementary test. Since $M_{\mathrm{true}}(r)$ tends to $\kappa$ and the two weights sum to one, $\Delta(r)$ tends to zero. For the restricted test, induct on the number of ternary digits. The contribution from the odd pullback already has a limit. Iterating the even pullback $n$ times leaves an oscillation at most $4^{-n}$ plus an arbitrarily small error. Thus $M_P(r)$ converges.

After dividing by $\kappa$, the limiting conditional probabilities satisfy $4p(P)=p(E(P))+3p(O(P))$. The odd term is rational by induction. The sequence of even pullbacks must repeat because there are only finitely many tests on this modulus. Subtracting the equations at two repeated tests gives the original probability as a ratio of rational numbers.

### Counting a fixed final word

For a word indexed by $a$ as above, write $s=r2^t/3^q$. When $r>2^t$, the exact density of targets having this successful final word is $d(s)/3^q$. Indeed, a prefix attaining gain above $s$ suffices. The possible correction at the end creates no extra limiting density. At a fixed prefix length, a linear multiplier below threshold eventually fails, and the long-prefix contribution is bounded by the same sparse-visit estimate used earlier.

The states at the beginning of the final word lie in one binary class and satisfy a ternary-approximable ancestor condition. These two tests are independent in density. The affine block maps this binary class injectively onto an arithmetic progression of step $3^q$. Dividing the resulting density by $d(r)$ and taking the gain limit gives the final-word formula.

If $r>2^t$, every qualifying path has length greater than $t$, since a shortcut step at most doubles the state. Each marked target therefore contributes at least one word. The limiting sum of the word proportions equals one by the weighted parity identity $\sum_a 3^{q(a)}=4^t$. The fraction with multiple incoming words is bounded by the excess above one, which tends to zero.

For $r>2^t$ the joint density among all targets with the two word specifications is exactly $d(s)/(3^q 2^u)$. The incoming test has finite approximants stable under translation by a power of three. The outgoing test has period $2^u$. The Chinese remainder theorem gives independence at each finite approximation, and the densities converge to that of the full incoming test.

## Reproduction

Use the pinned Frontier Lean workspace with the Formal Conjectures Collatz module already built. From this directory run

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The replay rebuilds six shared modules from the parent, nine chapters from the sibling `reachability` directory, then these chapters and their joint dependency audit in a temporary directory. The paths can be overridden with `COLLATZ_CORE` and `REACHABILITY_ROOT`. Set `LEAN_JOB` to a command wrapper to serialize builds. [checked.txt](checked.txt) records the Lean version, file hashes and axiom reports.

Work by OpenAI GPT-6 using Lean 4.33.1, Mathlib, Python and shell tools, building on the parallel counting and reachability results. The parent notes list background sources and tools. No priority claim is made. These are local Lean checks, with no Frontier verdict on the full conjecture.
