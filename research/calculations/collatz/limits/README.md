# Collatz first entries with a moving threshold

Fix the ordinary map $C$ with odd step $3x+1$. For a uniform positive integer $x\le X$ let $e_M(x)$ be the first value of the orbit in $[1,M]$, allowing time zero. Record $\bot$ if no such value occurs. Use total variation in the convention $\sup_E |p(E)-q(E)|$.

For each $M$ there is a **probability law** $\nu_M$ on the outcomes such that

$$
\big\|\mathcal L(e_{M(X)}(x))-\nu_{M(X)}\big\|_{\rm TV}\longrightarrow0
\quad\Longleftrightarrow\quad M(X)/X\longrightarrow0.
$$

The equivalence holds for every sequence of nonnegative integer thresholds. No regularity or monotonicity is assumed. $\nu_M$ is uniquely pinned down by the fixed-$M$ limit. This is an approximation by a family of laws. In general the threshold and hence the approximating law both change with $X$.

The [second part](Information.md) gives a separate sharp criterion for how much of the landing height and its ternary digits may be observed while the next shortcut parity bits still have an asymptotically independent fair distribution. This holds uniformly over finite prefixes of size at least $M$ and for the limiting law.

A more general estimate drives the proof. Given $\varepsilon>0$ choose a single integer $R\ge1$. Whenever $X\ge R(M+1)$ and $0\le f\le1$ has $f(x)=f(Tx)$ for every $x>M$, we have

$$
\left|\frac1X\sum_{x=1}^{X} f(x)-d(f)\right|\le\varepsilon,\qquad
d(f)=\lim_{Y\to\infty}\frac1Y\sum_{x=1}^{Y} f(x).
$$

Here $T$ halves even values and sends odd values to $(3x+1)/2$. First entry agrees on the two clocks because any skipped value on a step from above the barrier is larger than the starting value. The estimate applies simultaneously to all event indicators of any label that stays unchanged on those steps, with no restriction on the number of possible labels.

For necessity, consider $E=\{1,\ldots,\lfloor M/2\rfloor\}$. Entry there requires starting there. Thus $\nu_M(E)=0$ while the empirical probability is $\min(X,\lfloor M/2\rfloor)/X$. This gives the sharp obstruction for the range of thresholds.

## Consequences for the distribution of orbits

* There is an absolute $C_0$ with $\nu_{2^{128Q^4}}(\{\bot\})\le C_0/Q$ for integers $Q\ge2$. In particular the limiting mass of orbits that avoid $[1,M]$ goes to zero as $M$ grows.
* The **all-time minimum** has a natural limiting probability distribution, with convergence in total variation. On successful entry the future determines the global minimum from the entry value. A finite threshold therefore approximates the minimum except on an event of uniformly small limiting probability. This gives a limit with no mass escaping to infinity.
* For every natural-valued function $g(x)\to\infty$, the proportion of starts $x\le X$ whose orbit minimum is below $g(x)$ goes to one. The density of starts that reach $1$ exists. Its value is undetermined by these theorems.

* Give each component of the forward graph the label of its least starting point, with membership defined by meeting at possibly different times. Component labels have a limiting probability distribution. Two starts with the same component and same first-entry outcome cannot be separated by any label unchanged on ordinary steps above $M$. When entry fails, follow them until they meet. Otherwise follow each to the common landing. For every fixed $y$ the set of starts that eventually visit $y$ has a natural density.

The argument leaves open whether every positive integer reaches $1$. In particular the mass bound as $M$ tends to infinity cannot be evaluated at $M=1$ to give that result.

## Proof

Here is the argument for the uniform estimate. Let $a\ge0$ and $Q\ge2$ be integers, $w=Q^3$, $r=Q^4$, $M\le 2^{a+r}$. Constants are independent of $a,M,Q,f$.

1. **Near sample sizes.** [MovingThreshold.lean](MovingThreshold.lean) lifts the [earlier comparison](../bridge/) by an arbitrary offset $a$. Prefix averages at $2^{a+8r}\le Y\le X\le 2^{w+1}Y$ differ by $o(1)$ as $Q$ grows. The proof couples starts in blocks whose size ratio is $2^u/3^v$ and uses synchronous mergers with the odd-step counts included. [AbelWindows.lean](AbelWindows.lean) converts prefix estimates on this range to estimates for a normalized harmonic sum.
2. **Moving a harmonic window.** Write $J(m)$ for $\sum f(i)/i$ over $2^m\le i<2^{m+w}$. For $m\ge a+8r$ and $0\le t\le r$, replace both endpoints by $(3/4)^t$ times their original values at cost $O(Q^2)$ in the unnormalized sum. This longer move uses a different argument. Here are the details of [HarmonicTransfer.lean](HarmonicTransfer.lean).

   For $v$ modulo $3^j$ use its least nonnegative representative and form $F_j(\ell,v)$ by replacing $f(i)$ in $J(\ell)$ with $f(3^j i+v)$. Split the sum by parity and apply the shortcut step. At admissible heights $2F_j(\ell,v)$ differs by at most $2/Q^2$ from
   $F_j(\ell-1,A v)+F_{j+1}(\ell-1,B v)$,
   where $A v=v/2\bmod 3^j$ and $B v=(3v+1)/2\bmod 3^{j+1}$. The small discrepancy is from the harmonic denominators. This holds also with $w-F$ throughout.

   Subtract $((\ell-m+2j)^2+4(t-j))/Q^2$ from $F_j$, maximize over integer $\ell$ between zero and $m$, and take the positive part $U_j(v)$. The charge rules out all heights too small for the step. Its decrease on average pays the denominator error, giving
   $2U_j(v)-U_j(A v)\le U_{j+1}(B v)$ for $j<t$.
   At $j=t$, moving a window one octave changes its sum by at most one. The quadratic charge thus gives $U_t(v)\le F_t(m-2t,v)+Q^2$. See [QuadraticCharge.lean](QuadraticCharge.lean) and [TransportLaw.lean](TransportLaw.lean).

   Let $\rho_j$ be the Syracuse residue law at level $j$. For $j\ge1$ its recursion implies
   $\mathbb E_{\rho_j}(2U-U\circ A)=\mathbb E_{\rho_{j-1}}(U\circ B)$.
   The inequalities now telescope from level zero to the average of the last window at $Bv$ with $v\sim\rho_{t-1}$ when $t>0$. Applying both signs bounds the error by $5Q^2$. See [SyracuseLaw.lean](SyracuseLaw.lean).

   Tao's fine-scale mixing estimate permits averaging the higher ternary digits of the residue with error $O(w/Q^2)$. Variations within blocks of $3^{Q^2+1}$ consecutive offsets are $O(w/Q)$ by the [synchronous pair bound](../twins/). This replaces the residual average by the uniform one. Summing all progressions and correcting the denominators gives precisely the desired shift up to the error above. See [SmoothLaw.lean](SmoothLaw.lean), [PhaseVariation.lean](PhaseVariation.lean) and [MixingProof.lean](MixingProof.lean).
3. **Arbitrary separation.** Round the shifts to dyadic endpoints and concatenate a bounded number. This compares $J$ at starting exponents differing by at most $160r$. The harmonic mass of each window lies between $w/2$ and $w$. Normalize by that mass and use the same comparisons for the constant function one. Doubling $Q$ multiplies width by eight, so partition the new window into eight old ones. The normalized means centered at starting exponents $a+8Q^4$ and $a+8(2Q)^4$ differ by $O(1/Q)$. Telescoping the geometric series gives a bound independent of the number of doublings. [AllWindows.lean](AllWindows.lean) reaches every higher octave this way.
4. **Limits.** Return to prefix averages using the first step. This proves a uniform Cauchy estimate, then convergence. Using the free offset $a$ gives [relative_density](RelativeDensity.lean), with the endpoint change to $1,\ldots,X$ included. [CountableLaw.lean](CountableLaw.lean) passes from event estimates to a countably additive law by approximation with finite empirical supports. [FirstEntry.lean](FirstEntry.lean) and [EntryThreshold.lean](EntryThreshold.lean) prove the claimed equivalence.
5. **Missed barriers.** Take $a=128r$ with threshold $2^a$. On an octave $[2^m,2^{m+1})$ of the central window set $n=m+1\le137r$. Missing the threshold forces more than $80r$ odd steps by time $n$. The sum of squares of twice the odd count minus $n$ over the complete block $[0,2^n)$ is exactly $2^n n$. Apply the second-moment bound, then the harmonic comparison with the limit. See [MissingMass.lean](MissingMass.lean), [MinimumLaw.lean](MinimumLaw.lean), [NaturalBounds.lean](NaturalBounds.lean) and [ComponentLaw.lean](ComponentLaw.lean).

## Sources and scope

This development uses the Syracuse recursion and fine-scale mixing from [Terence Tao's 2019 paper](https://arxiv.org/abs/1909.03562). We port the relevant part of [Trevor Morris's Lean formalization](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096) to the Frontier pin. See [TAO-NOTICE](TAO-NOTICE), [TAO-LICENSE](TAO-LICENSE) and the compatibility patch. The upstream repository credits Claude agents. OpenAI GPT-6 prepared the port and this proof.

Related work includes [Lucas Valbuena on fixed basins and labels](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/tree/HEAD/paper), which credits [L. Mazur's transport](https://www.proofatlas.ai/formalizations/natural-density-log-time-collatz/) and Said Duran's coalescence results, [David Leen's work on the law of the minimum](https://doi.org/10.5281/zenodo.23268764), [Idris Ali Shaik on natural-density descent](https://github.com/shaikidris/FirstPassageLinearTransport) and [Hiroyuki Nashida's stronger power saving for avoiding a fixed barrier](https://github.com/harappa/collatz-fixed-barrier-power-saving). These references give context. The replay does not assume their conclusions. We make no priority claim.

## Verification

From a Frontier checkout with the pinned Lean 4.33.1 toolchain and Mathlib, run `python3 research/calculations/collatz/limits/replay.py`. This fetches the fixed Git commit named in the notice. To use an existing clone set `TAO_REPO` to its path. The script applies the patch to temporary copies, checks every selected source digest and builds the dependency chain and [chapters](chapters.txt) in order. It rejects warnings, nonzero exit codes and axiom reports containing anything beyond propext, Classical.choice and Quot.sound. This is direct Lean verification of partial results. Frontier's proof checker asks for the entire conjecture or its negation.

The [clean replay](checked.txt) passed all 117 modules, including 33 pinned external sources, with 56 axiom reports. The output includes messages from intermediate `linarith` and `ring` attempts in the external sources. All files compiled successfully with warnings treated as errors.
