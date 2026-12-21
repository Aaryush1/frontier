# Randomness after a first landing

Start uniformly in $\{1,\ldots,X\}$ with $X\ge M$. Write $Y$ for the first landing of the ordinary Collatz orbit at or below $M$, allowing the initial point. Assign $\bot$ when no such landing occurs. Another permitted source is the [limiting first-entry law](README.md) $\nu_M$ obtained by sending $X$ to infinity at fixed $M$. This page concerns the next limit, as **$M$ itself tends to infinity**.

## How much can we observe while retaining fair parities?

Reveal the last $j$ ternary digits of $Y$ and a label obtained by cutting its possible heights at most $B$ times. Cuts may be chosen arbitrarily before observing the start. For instance, one cut reports whether $Y$ exceeds a specified fraction of $M$. The labels on the resulting intervals may repeat.

Compare two experiments.

1. Record this information together with the first $k$ parity bits starting at $Y$, using the shortcut step $T$. The bit at time zero is the parity of $Y$.
2. Record the same information, replacing the bits by $k$ independent fair coin tosses independent of everything observed.

Keep $\bot$ identical in both experiments. Distance is total variation, or the largest absolute discrepancy in the probability of an event involving **all** recorded information, including the full bit word. We take the worst case over height cuts. For any schedules $k\ge1$, $B\ge1$, $j\ge0$ the distance tends to zero **if and only if**

$$
\frac{B\,3^j 2^k}{M}\longrightarrow0.
$$

This holds for each sequence of sample sizes $X(M)\ge M$ and for the limiting laws. The source may even switch between the two with $M$. With one height cut and no ternary digits we can therefore see nearly $\log_2 M$ fair bits if the gap from $\log_2 M$ goes to infinity. The necessity concerns uniformity over cuts, so it does not assert that each particular partition exhibits the obstruction.

See [fair_parities_iff](FairParity.lean). This is an average over starting points. The future of any given landing is deterministic.

## Arbitrary moduli

Replace the bits by $Y\bmod d$, compared with an independent uniform residue. Let $d=d(M)\ge2$. The size condition becomes $B3^j d=o(M)$. If $3\nmid d$ this is necessary and sufficient, by [independence_iff](SharpBins.lean). In general we also need to account for multiples of three.

* For $\nu_M$ the exact additional condition is that $3\nmid d$ eventually. See [entrance_independence_iff](SharpEntrance.lean).
* For finite samples, along the indices where $3\mid d$ we must eventually have $j=0$ and must have $(X-M)/X\to0$. The condition is vacuous if these indices are finite. See [sample_independence_iff](SharpSamples.lean).

[Balanced](LandingBins.lean) represents all event tests. In the comparison law, retain the actual distribution of the observed label and weight each successful landing by the fraction of uniform residues accepted at its label. The missing outcome contributes equally to both probabilities and cancels. [LandingParity.lean](LandingParity.lean) proves that length-$k$ shortcut parity words and residues modulo $2^k$ are in bijection.

## Proof of uniformity

**First truncate to bounded ratios.** Given a tolerance, [uniform_entry](FirstEntry.lean) lets us replace all $X$ above $R(M+1)$ and the limiting law itself by the sample of size $R(M+1)$ with small error on every event. $R$ is fixed before $M$ grows.

**Then truncate time.** Take $n=20k$ with $2^{2k}\ge2R+1$ and $M\ge2^n$. If the odd count $q$ in $n$ shortcut steps is at most $11k$, the bound

$$
2^n T^n(x)\le 3^q(x+2^n),\qquad 3^{11}\le 2^{18}
$$

puts $T^n(x)$ at or below $M$ for every $x\le R(M+1)$. Otherwise $2q-n>2k$. Repeating the variance identity on binary blocks shows $\sum_{1\le x\le X}(2q-n)^2\le 2Xn$ for $X\ge M$. Thus the exceptional fraction is at most $10/k$. See [EarlyLanding.lean](EarlyLanding.lean).

**Translate the endpoint.** For a path that lands at time $i\le n$ after $q_i$ odd steps, change the start by adding $2^i3^{n-q_i}a$. All its earlier states increase, every earlier parity is preserved and the landing increases by $3^n a$. If it stays below the cutoff, the first landing time remains $i$. This gives an injection since the new path recovers $i$ and $q_i$. Starts leaving the sample cost at most $6^na$ points. At most $(n+1)2^n3^na$ short paths end in the excluded top band, since a landing, its time and the starting class modulo $2^n$ identify the start.

Apply the injection to an event and to its complement. For any $\varepsilon>0$ there are integers $n,L$ such that for all $M\ge L$ and $0\le a\le M/L$, translating every successful landing by $3^na$ changes the law by at most $\varepsilon$ in total variation. The translation is on the nonnegative integers, with $\bot$ fixed. See [LandingLift.lean](LandingLift.lean), [LandingCount.lean](LandingCount.lean) and [EntrySmoothing.lean](EntrySmoothing.lean).

**Average the translates.** A finite set $S$ captures at most $|S|$ of the translated points from any one successful landing. This gives a uniform bound $\Pr(Y\in S)\le\varepsilon+C_\varepsilon |S|/M$ for every $M\ge1$. In particular **every set of $o(M)$ landing values has probability $o(1)$**, even for all finite samples $X\ge M$. See [SparseEntry.lean](SparseEntry.lean).

For $3\nmid d$, use $a=3^j r$ with $0\le r<d$. These translates keep the last $j$ ternary digits and sweep out the residues modulo $d$ exactly once. A change of the height label requires crossing a cut. At most $B3^{n+j}d$ possible starting heights can do so. The bound for sparse sets applies because $n$ is fixed before taking the limit. This proves [bin_independence](LandingBins.lean).

## Why the scale is sharp

Suppose $M\le N B 3^j d$ for a fixed positive integer $N$ along a subsequence. Partition the heights into successive blocks of width $W=3^j\lfloor d/2\rfloor$. Given the block number and the last $j$ ternary digits, at most $\lfloor d/2\rfloor$ residues are possible. Testing this short list gives an advantage at least $\Pr(Y\ne\bot)/2$ over the independent uniform residue.

The full partition uses at most $3NB$ cuts. To use only $B$ at once, clip the block number at $b$ and compare with clipping at $b+B$. The change in any event discrepancy equals the discrepancy for the block number clamped between $b$ and $b+B$, minus the discrepancy with a constant label $b$. Both tags require at most $B$ cuts. Start with the constant zero label and telescope $3N$ such changes. If all $B$-cut discrepancies are at most $\varepsilon$, the large discrepancy is at most $(6N+1)\varepsilon$. This conflicts with vanishing error since $\Pr(Y=\bot)\to0$. See [ClippedBins.lean](ClippedBins.lean) and [BinObstruction.lean](BinObstruction.lean).

## The factor three

An odd shortcut step can never output a multiple of three. A landing divisible by three therefore has a prefix of pure halvings. At fixed $M$, the number of such starts up to $2X$ is at most $M$ plus the count up to $X$. Taking the limit gives zero mass, by [TernarySupport.lean](TernarySupport.lean). An independent residue for a modulus divisible by three would give a multiple of three with probability $1/3$ on success. Observing even a single ternary digit also lets us detect the mismatch directly.

For a finite sample, any start landing at a multiple of three is either a multiple of six or is at most $M$ and congruent to three modulo six. Its probability is at most $(X+M+12)/(6X)$. This forces $(X-M)/X\to0$ on the problematic subsequence. Conversely, when this ratio vanishes, discard the small fraction starting above $M$. The immediate landings are uniform on $[1,M]$, where averaging translations by $0,\ldots,d-1$ costs $O(Bd/M)$ including the cuts. See [ThirdTest.lean](ThirdTest.lean) and [FlatPrefix.lean](FlatPrefix.lean).
