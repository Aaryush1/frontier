# Simultaneous mergers across an entire interval

Fix $F$ equal to the shortcut map $T$ or ordinary Collatz map $C$. Start $H$ trajectories at $x,x+1,\ldots,x+H-1$. When do they all agree **at the same time**?

The characteristic scale of the deadline is the square of the bit length of the window. If $H=2^{o(\sqrt n)}$, almost every interval of length $H$ merges by time $n$ on both clocks. If $\log_2 H$ is much larger than $\sqrt n$, a simultaneous merger by $n$ occurs only rarely on sufficiently long samples. The proofs allow the length of the interval to grow with the deadline. None of the estimates rule out isolated infinite trajectories or nontrivial cycles.

## Finite estimates

Take $x=a+di$ with $0\le i<L$, $a\ge0$ arbitrary and $d$ odd. Let $N_F(n,x,H)$ count the distinct endpoints $F^n(x+j)$ for $0\le j<H$. Define

$$
B=\sum_{i<L}\mathbf1_{N_F(n,a+di,H)>1},
\qquad
A=\sum_{i<L}\left(N_F(n,a+di,H)-1\right).
$$

Thus $B$ counts intervals still split, and $A$ counts additional distinct endpoints. The Lean namespace is `CollatzVisits.Windows`.

For $m\ge1$ and $1\le H\le2^m$, there is an absolute constant $D$ with

$$
\sqrt{n+1}\ B \le D m (L+2^{\lfloor n/2\rfloor}).
$$

The same bound holds for $A$ when $n\ge800m$. The proof gives a large constant. See `actual_upper` in [WindowOutcomes.lean](WindowOutcomes.lean).

For $2^m\le H$ and $1\le m\le n+1$, put $k=n+1-m$ and $J=\max(0,L-H-2^{n+2})$. Then `actual_lower` gives

$$
B\ge\frac{mJ}{\sqrt{m^2+3k}},
\qquad
A\ge\frac{mJ}{\sqrt{2k+3}},
\qquad
B\ge(1-e^{-m^2/(2k)})J \quad(k>0).
$$

If $2^{n+1}\le H$, then $B\ge J$ by `actual_onset`. In particular for $H=2^m$ with $m\ge1$ and $L\ge2(H+2^{n+2})$, $B/L$ has order $\min(1,m/\sqrt{n+1})$. The two estimates for $A/L$ match up to constants when $n\ge800m$.

On the exact samples $L=2^r$, $r\ge n+1$, $a\ge H+2^{n+1}$ and $2^m\le H$, the fraction of successful intervals is at most

$$
\frac{L-B}{L}\le e^{-m^2/(2(n+1))}.
$$

This is `stretch` in [WindowPlateau.lean](WindowPlateau.lean). For the opposite regime, `growing` in [WindowDensity.lean](WindowDensity.lean) applies to every eventually positive integer function $M(n)=o(\sqrt{n+1})$. For every $\varepsilon>0$, at all sufficiently large deadlines $n$, fewer than $\varepsilon L$ starts fail to merge all $H$ trajectories on **both** clocks for $1\le H\le2^{M(n)}$, $L\ge2^{\lfloor n/2\rfloor}$ and all $a,d$ as above. The common endpoint may depend on the map.

## Proof guide

### Follow all starts with the same unread digits

Represent each current state by a label $(q,j)$, meaning $3^q u+j$ where $u$ is the unread high part of the parameter and $q$ counts odd departures. Begin with $(0,j)$ for $j<H$. Reading a common bit $b$ advances the label to

$$
(q+\epsilon,T(3^q b+j)),\qquad \epsilon=(3^q b+j)\bmod 2.
$$

Equal labels have identical futures, so retain only distinct labels. The mean of a statistic of the final cardinality is exactly the binary-tree average on every complete block of an odd progression. See [WindowLift.lean](WindowLift.lean) and [WindowAverage.lean](WindowAverage.lean).

### Reduce a large window to a chain of modest total cost

Keep a common real $r$ initially zero, updated to $(r+b)/2$ as each digit arrives. The displacement $R=j-3^q r$ is nonnegative and becomes $(3^\epsilon R+\epsilon)/2$. If $W$ is the sum of $\sqrt R$ over distinct labels, averaging over the next bit gives $\mathbb E W'\le0.97W+\#\text{labels}$. At most $10{,}000$ labels at a given height have $R<10{,}000$ because the possible displacements lie on a translated integer lattice. Every other label costs at least $100$. With maximum height at most $U$, this proves

$$
\mathbb E W'\le0.99W+10{,}000(U+1).
$$

See [WindowErrors.lean](WindowErrors.lean) and [WindowPrice.lean](WindowPrice.lean).

Join successive labels ordered by height. The excess population after further steps is bounded by the number of these edges whose endpoints remain distinct. For an edge of height difference $g$, the [pair bound](../twins/README.md) costs a constant times $1+g+\sqrt{R_1}+\sqrt{R_2}$ divided by the square root of the remaining time plus one. The height increments telescope, and each displacement is charged at most twice. The resulting cost is $O(U+1+W)$. Initially $W\le4^m$ and the maximum height increases by at most one per turn. Taking $200m$ turns first makes the expected cost $O(m)$, even for exponentially many starts. See [WindowChain.lean](WindowChain.lean), [WindowWarm.lean](WindowWarm.lean) and [WindowCap.lean](WindowCap.lean).

### Obtain matching lower bounds without independence

When $H\ge2^m$, every branch has all heights $0,\ldots,m$ after the first $m$ steps. In fact an odd progression of labels at a single height breaks into two half-length odd progressions at consecutive heights on either bit. See [WindowSpread.lean](WindowSpread.lean).

* The two extreme heights differ by $m$. At every subsequent turn the absolute difference either stays put or makes a symmetric unit move with reflection at zero. The first and third moment bounds from the pair calculation give the lower bound for failure. For the early-time estimate, the conditional expectation of $e^{-z\cdot\text{height difference}}$ increases by a factor at most $\cosh z\le e^{z^2/2}$ for $z\ge0$. Take $z=m/k$. See [WindowSurvival.lean](WindowSurvival.lean) and [WindowExponential.lean](WindowExponential.lean).
* To bound excess population, choose one label at every height $j$. Its additional odd count after $k$ steps has the binomial law $\operatorname{Bin}(k,1/2)$. Fix $s$, retain labels with additional count exactly $s$, and also allow smaller counts for $j=0$ and larger counts for $j=m$. All retained heights are distinct. The expected number retained equals $1+m2^{-k}\binom{k}{s}$ by the marginal laws alone. Take $s=\lfloor k/2\rfloor$ and use the elementary central coefficient estimate $2^{-k}\binom{k}{s}\ge1/\sqrt{2k+3}$. See [WindowSelect.lean](WindowSelect.lean) and [WindowLower.lean](WindowLower.lean).

Finally, the physical population at time $n$ on either clock is at most the joint population at shortcut time $\lfloor n/2\rfloor$. For $x\ge H+2^{n+1}$ it is at least the joint population at shortcut time $n+1$, by separation of distinct affine slopes. [WindowClocks.lean](WindowClocks.lean), [WindowSample.lean](WindowSample.lean) and [WindowBounds.lean](WindowBounds.lean) implement this comparison and the boundary corrections.

## Verification and attribution

Use the pinned Lean environment of the [parent chapter](../README.md), with the formal Collatz import prepared. From this directory run

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The replay builds local modules and their dependencies in the parent and [twins](../twins/) directories in a fresh temporary folder, treating warnings as errors and checking the [axiom audit](AuditWindows.lean). See [checked.txt](checked.txt) for the source hashes and audit. This is direct Lean verification of partial results. The full Frontier problem remains open.

For related work see David Leen's [quantitative synchronization](https://doi.org/10.5281/zenodo.23268754) and [exact rates](https://doi.org/10.5281/zenodo.23268750) preprints, which credit Said Duran for the earlier resolution of Gao's conjecture. These preprints also discuss growing blocks and a leading constant for adjacent starts. This replay builds its coupling from the local sources.

Developed by OpenAI GPT-6 in the collaborative Collatz investigation with Lean, Mathlib, Formal Conjectures, Python and shell tools. No priority claim is intended.
