# Every sufficiently large block length

The number of distinct length-$n$ blocks along any nonrepeating trajectory, divided by $n$, tends to infinity. There are no exceptional lengths in the limit. [ParityGrowth.lean](ParityGrowth.lean) proves this for both maps and gives the converse. For any fixed start this limit holds exactly when the orbit is unbounded.

## A finite version

Choose any natural numbers $C,J$. There are $R\ge1$ and $n_0$ with the following property. For any $n\ge n_0$ and any starting value $x\le 2^{Jn}$, suppose the states at times $0,\dots,Rn$ are distinct. Among the $Rn$ blocks of length $n$ starting at times $0,\dots,Rn-1$ there are **more than $Cn$ distinct blocks**. The last block can extend past the last specified state. The constants are uniform in the starting value subject to the indicated bit bound.

See [the definition](PrefixDef.lean) and the proofs of `shortcut_prefix` and `ordinary_prefix`. This implies the asserted limit for any fixed starting value with no repetitions. For a bounded trajectory, two equal states force eventual periodicity and a uniform bound on the total number of blocks of any given length. It follows that the ratio then tends to zero.

The [window and cycle statements](ExtendedGrowth.lean) include a uniform conclusion on hypothetical large positive primitive cycles. If the period is $s$, with $\lfloor\log_2 s\rfloor\le Jn$ and $s>Rn$, the number of distinct cyclic length-$n$ factors exceeds $Cn$ for sufficiently large $s$. The proof rotates to the minimum and uses the [polynomial bound on that minimum](../complexity/README.md). None of these results eliminates all nontrivial cycles or proves that every orbit is bounded.

## Why few observed blocks would be impossible

We give the idea of the proof for the shortcut map. Put $T(x)=x/2$ for even inputs, $T(x)=(3x+1)/2$ for odd inputs and $x_t=T^t(x)$. Suppose there are at most $4Cn$ different blocks of length $4n$ beginning in the observed range. We consider arbitrarily large bad scales $n$, allowing the starting value to vary. The proof only needs the following six steps.

### 1. Find a high interval with many parsed prefixes

Use the [finite graph argument](FiniteMarks.lean). Near width $4n$ one can choose a width with few right-special words, meaning words with both possible outgoing bits. The proof appends a low-complexity aperiodic [tail](Splice.lean) after the observed prefix. Every comparison on the true orbit remains within the observed range.

An arc between consecutive marks is fixed by its initial mark and its first outgoing bit. Its word is determined through the full next marked block. Two occurrences cannot both have a state less than $2^n$ along the arc, even at different offsets. Indeed, identify the occurrence with larger initial state and consider its low offset. The order of states is preserved at equal offsets because their parity bits agree and each branch is strictly increasing. At that offset both states are now below $2^n$ with the same next $n$ bits. They must coincide, contrary to injectivity. This leaves a bounded number of arcs containing low states.

It follows that for any fixed number $m$ of requested endpoints and separation $D$, a sufficiently long linear prefix contains times $t_1<\cdots<t_m$ at distances at least $Dn$ apart. All intervening states are at least $2^n$. The prefixes ending at these times are powers of words concatenated from a **common vocabulary** of at most $q$ words of length at most $Hn$. Both $q,H$ depend only on $C$. The number of pieces can depend on $D,m,C$.

### 2. Bound all selected states uniformly

The [height theorem](README.md#the-uniform-height-argument), with the [variable-start coding](UniformCoding.lean), gives $x_{t_i}\le 2^{Ln}$. Choose $m=2q+3$, then $L$ depending only on $q,H,J$, then $D=mL+1$. This order is possible because the bound $L$ is independent of the number of pieces and of the length of the inspected interval divided by $n$.

### 3. Get a short polynomial relation

Let $k_i$ count odd inputs before $t_i$. Work in the field of rational sequences modulo the free ultrafilter used in the height argument. Denote the three rates by $\lambda_\infty,\lambda_2,\lambda_3$. The [indexed coding](IndexedCoding.lean) expresses all the selected states in the span of at most $2q+2$ common coefficients over the field of rational functions in finitely many independent moving powers of 2 and 3. Include the clocks $3^{k_i}/2^{t_i}$ in this same moving group.

There are more states than coefficients, which supplies a [nontrivial polynomial relation](IndexedDependence.lean). Applying the [minimal relation inequality](MinimalCost.lean) gives a relation $\sum_i P_i x_{t_i}=0$ in which the local monomial weights of all $P_i$ are bounded by a common triple $W_\infty,W_2,W_3$ with sum at most $mL$. Every monomial is balanced across the three places, so its 2-weight lies in the interval $[-W_\infty-W_3,W_2]$ of width at most $mL$.

### 4. Separate the coefficients at the prime two

Set $Z_t=2^t x_t/3^{k_t}$. Rewrite the relation as $\sum_i Q_i Z_{t_i}=0$ by multiplying each coefficient by $3^{k_i}/2^{t_i}$ and clearing a common monomial. The 2-weights of each block of terms shift by $t_i/n$ in the limit, up to a common offset. The [gap](ClockShift.lean) is at least $D>mL$. Hence the supports of the $Q_i$ are [pairwise disjoint](Separate.lean).

### 5. Compare in the ordinary absolute value

For a nonzero polynomial in the moving units its real rate equals the maximum real weight on its support. [PureRate.lean](PureRate.lean) proves this using the same principal inequality applied to the input $1$ and its polynomial multiple. In particular $S=\sum Q_i$ is nonzero, and each nonzero $Q_i$ has real rate at most that of $S$.

On the high interval $Z_t$ is positive and nondecreasing. Its relative change in one step is zero or $1/(3x_t)$. Thus for $Z=Z_{t_m}$ the [telescoping bound](ClockEstimate.lean) gives
$$2^n|Z-Z_{t_i}|\le t_m Z.$$
Because $t_m$ is at most linear in $n$, the real rate of a nonzero difference is at least $1/2$ below that of $Z$. The exact identity
$$S Z=\sum_i Q_i(Z-Z_{t_i})$$
is now impossible. Each nonzero term on the right has real rate at most $\lambda_\infty(SZ)-1/2$. A fixed finite sum cannot increase that rate. This is [clock_independence](ArchRigidity.lean).

### 6. Finish the quantifiers

[HighExclusion.lean](HighExclusion.lean) assembles the contradiction. [PrefixFour.lean](PrefixFour.lean) gives the finite statement at multiples of four. Rounding the width down and restricting starting positions handles arbitrary lengths. The [clock transfer](OrdinaryPrefix.lean) uses the fact that an ordinary block of length $2n-1$ starting on a shortcut boundary determines $n$ shortcut bits.

The argument is qualitative. It does not supply a numerical cutoff $n_0$. The axiom audits and replay instructions are in the [main chapter](README.md#verification).
