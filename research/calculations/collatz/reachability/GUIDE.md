# Reading the proofs

The point of the two tests is to separate a state's ancestors from its future. For example, the shortcut path $3,5,8$ witnesses a rise by more than a factor of two before a drop below $3$. It also certifies that $8$ is reached from below half its height. These statements have different denominators when counted over a range. The source is $3$ in the first test and the target is $8$ in the second.

## 1. A path is affine once its parities are fixed

Let $q$ count the odd inputs in the first $t$ shortcut steps. The path from a start $m+2^t k$ has the same first $t$ parities as that from $m$, and its endpoint differs by $3^q k$. Write

$$2^t T^t(m)=3^q m + E.$$

The correction $E$ depends on the parity word. The common modules [Sparse](../Sparse.lean) and [MergeBarrier](../MergeBarrier.lean) give pointwise bounds. [Counting](Counting.lean) adds exact sums over dyadic blocks, even along an arithmetic progression of odd slope. Its section `Stats` proves that the sum of $4E$ over a complete block equals $t4^t$.

Every finite **source** test therefore concerns binary residue classes once small starts are discarded. The corresponding finite **target** test for the shortcut map concerns ternary classes. The difference between these periods will be important.

## 2. Count targets, including arbitrarily late arrivals

[Backward](Backward.lean) deals with the upper bound. If a target is hit from below the cutoff, start the witnessing path at its **last** value below that cutoff. The rest of the path stays above it.

* For a short remaining path, trace potential predecessors of the target. A branch with $d$ odd letters and adjusted length $w$ receives a budget proportional to $3^d/4^w$. Its two children get exactly one quarter and three quarters of that budget. Once the multiplier crosses the required threshold, a congruence modulo $3^d$ bounds the number of targets. This gives the factor $4^{-h}$.
* For a long path, its initial segment cannot descend far. Weighting a word by $(12/7)^q$ bounds the number of possible roots of these segments. Counting only those roots would miss their later visits. The lemma `visited_bound` controls the entire union of their orbits. Below $2^k$ it costs at most $7(85/44)^k$ plus $k^2$ times the number of roots.

[Lower](Lower.lean) supplies a first lower bound from a fixed word length. [CrossingBound](CrossingBound.lean) removes the loss depending on $h$ by combining many lengths. It uses words with $3q_j>2j$ at every nonempty prefix $j$ and groups them by odd count near the crossing of the gain threshold. Counting words alone would overcount targets. For two levels $q\ge r$ the overlap estimate decays as $(27/32)^{\lfloor(q-r)/3\rfloor}$. The proof records the first $3\lfloor(q-r)/3\rfloor$ input bits and a quotient of the affine correction. Summing this estimate bounds the second moment by $192$ times the first. Cauchy–Schwarz now gives at least $3^D/(1728\cdot4^h)$ distinct target residues modulo $3^D$, with $D=18(h+1)$.

[GainDensity](GainDensity.lean) lifts those classes to integer targets. The finite-shell lower bound pays another factor four to allow incomplete blocks. [Approximants](Approximants.lean) proves existence of the natural densities by comparing the unrestricted path search with a bounded search. At $J=64a$ steps, a further $J$-step advance bounds the entire future of all exceptional roots and gives the uniform cutoff error. The finite tests become periodic above a finite cutoff, so their frequencies converge. The unrestricted frequencies form Cauchy sequences.

## 3. Count starts before the first drop

[Excursions](Excursions.lean) takes the opposite point of view. Stop a shortcut path when it first falls below its start or first exceeds $2^g$ times its start. At a fixed finite horizon the affine correction is small relative to all sufficiently large inputs. The event then depends only on the initial binary residue. Failure of both exits through time $27a$ has density at most $2^{-a}$ by the weighted parity count.

[StoppedPaths](StoppedPaths.lean) sharpens the constants. The linear multiplier starts at $1$ and has children scaled by $1/2$ and $3/2$. Averaging preserves its value. At the first downward exit the multiplier is at least $1/2$. At the upward exit it is at most $3\cdot 2^g/2$. Retaining the exact two-step cases improves both overshoot estimates. The Lean proofs use finite sums and inequalities on the binary tree.

The same chapter also explains why longer source tests are necessary at higher thresholds. Choose successive parities that keep the multiplier in $[1,3)$, taking an odd step below $2$ and an even step otherwise. For $g\ge2$ the test remains undecided. By factoring a proposed period as $p=2^t b$ with $b$ odd, a length-$t$ prefix can be followed by incompatible continuations at starts separated by $p$. The proof gives a disagreement in every sufficiently late interval of length $p4^g$. This yields a positive density of disagreement with each eventually periodic approximation.

## 4. Put the past and future together

[JointLaw](JointLaw.lean) first proves a general result for finite tests of coprime periods. By the Chinese remainder theorem each pair of allowed residues corresponds to exactly one class modulo the product. Hence the joint limiting frequency is the product. The approximation bounds in the preceding sections allow both horizons to grow, giving `shortcut_independence`. This concerns a randomly selected height in a growing interval. It does not assert independence of successive points on one orbit.

Every ordinary excursion begins at an odd input. At odd targets, ordinary and shortcut backward reachability agree. At an even target $2y$, ordinary gain above $2^{h+1}$ is equivalent to shortcut gain above $2^h$ at $y$. Indeed, reaching $2y$ is immediately followed by the shortcut state $y$. Conversely, a shortcut path ending at $y$ at a positive gain must contain the ordinary predecessor $2y$ on its last step. Exactly half of the marked shortcut targets are odd in density, by independence with the threshold-one excursion. This proves the formula for $D_{h+1}$.

## 5. The remaining barrier to boundedness

[EscapeTests](EscapeTests.lean) proves `bounded_iff_diagonal` and the moment tests. On an unbounded orbit from $x$, consider the first crossing above $2^h x$. It occurs by a step of size at most four times the preceding value. For every sufficiently large $N$ there is a growing threshold $h$ with such a crossing below $N$ and $N<16\cdot2^h x$. At weight two this single state contributes at least $1/(16x)$ to the empirical sum. The fixed-threshold terms below it already converge to the corresponding partial sum of the predicted series. This proves the gap in `excess_ordinary`.

Conversely, the sparse-visit estimate and the cutoff argument give the uniform envelope

$$28(85/88)^h+20000(h^2+1)/2^h$$

for empirical ordinary target frequencies at every $N$. Dominated convergence yields the unconditional exchange theorem for $0\le r<88/85$. Moving this range up to $r=2$ would require a stronger estimate.

## 6. Obstructions to a smaller-orbit induction

Try proving convergence by finding a meeting with a smaller trajectory. A start $x=2^t(L+i)-1$ has $t$ odd shortcut steps and reaches $3^t(L+i)-1$. An early meeting implies that a smaller path also reaches this endpoint. Reversing the prescribed suffix constrains the offset at each inverse branch. Counting offset classes and removing a duplicated congruence reduce the share of short mergers.

[ShiftedReach](ShiftedReach.lean) and [LongWindows](LongWindows.lean) advance the candidate destinations along an odd-slope arithmetic progression. A long arm that survives this advance has unusually many odd inputs, and coalescences of distinct paths cost at most the advance length per root. [Protected](Protected.lean) makes these estimates uniform on dyadic windows and chooses $t=\lfloor\log_2 N/20\rfloor+1$ to obtain the intrinsic lower bound. Its upper bound uses the actual ordinary time $j+q_j$ of $j$ shortcut steps. Either this exceeds the allowed interval or the absence of a smaller meeting forces $T^j x\ge x$. Both cases imply a high parity weight.
