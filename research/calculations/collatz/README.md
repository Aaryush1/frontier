# Individual Collatz trajectories

These are partial Lean results about the ordinary map `CollatzConjecture.collatzStep`
and the shortcut map `CollatzVisits.T`, which combines an odd step with its
forced halving. The full convergence conjecture remains open. The proofs
use the pinned Frontier Lean environment. No catalog statement, checker
or problem source is changed.

## Results and proofs

* [Predicting the first-entry time](passage/README.md) gives a uniform $O(K/\sqrt{\log(N/(M+1))})$ bound on the chance of a hit in one of $K$ times chosen separately for each endpoint of any target in $[0,M]$, for starts below $N$ with $N/(M+1)$ sufficiently large. It also treats windows of adjacent starts, both clocks and growing time moduli.
* [Two clocks at first entry](joint/README.md) gives the exact condition for joint uniformity of the shortcut and ordinary time remainders, independently of the landing value. For equal growing moduli there are matching bounds of fourth-root order in the logarithm of sample size along a sequence of scales.
* [Finite affine walks and cycle rates](lattice/README.md) gives a sequence of exact rational sums with limit zero precisely when the conjecture holds. Its exponential growth rate detects nontrivial cycles. The proof also gives a separate test for unbounded trajectories. The required limiting estimate remains open.
* [Parity blocks on a nonrepeating orbit](words/Uniform.md) proves that the number of distinct length-$n$ parity blocks divided by $n$ tends to infinity. The [finite theorem](words/ParityGrowth.lean) finds the blocks in a linearly long prefix uniformly over starts with linearly many bits. Both clocks satisfy the result. Their parity words are [automatic or exponentially morphic](words/README.md) exactly for bounded trajectories.
* [Compression and edit distance](words/Parsing.md) shows that on a nonrepeating orbit the number of phrases in a Lempel–Ziv parsing of the first $N$ parity bits grows faster than $\log N$. This also holds for the [grammar size](words/Fragments.md) and for the edit distance to any word with a fixed linear bound on block complexity. Other restrictions concern [arithmetic gaps](words/ArithmeticGaps.md) and [small digit sums](words/Digits.md).
* [Visits to arbitrary intervals](intervals/README.md) proves that every trajectory has at most $C N^h/(1+\log N)^{3/2}$ distinct states in any interval of length $N\ge 1$, uniformly in the starting point and interval location. Here $h\approx0.9499555272$. See also [summability at the same exponent](critical/README.md).
* [Stopping times and endpoint losses](ballot/README.md) gives matching upper and lower estimates for the number of starts that stay strictly above their initial value, the number of different endpoints among them, and the difference of those counts. In any interval of length $N\ge 2^m$ at $m\ge38$ shortcut steps, all three have order $N/(2^{(1-h)m}(m+8)^{3/2})$. The same holds at the corresponding ordinary horizon. The proof includes an [explicit infinite family of synchronized mergers](ballot/Collision.lean).
* [Synchronous meetings for a fixed gap](twins/README.md) gives matching upper and lower bounds of order $1/\sqrt{n+1}$ for the proportion of starts $x$ where the trajectories from $x$ and $x+h$ are still distinct at step $n$. Here $h$ is a fixed positive integer and the estimate holds on all sufficiently long progressions of odd step size, uniformly over their location. For either map the trajectories eventually agree for a density-one set of starts.
* [How the starting gap affects the meeting time](displacements/README.md) gives a proper translation-invariant metric on the integers. Its distance at a gap $h$ controls the proportion still distinct at step $n$, up to a factor of order $1/\sqrt{n+1}$, in the stated sampling range. For nearly all $J$-bit gaps the distance has order $\sqrt J$.
* [Simultaneous mergers across an entire interval](windows/README.md) identifies the time scale $(\log H)^2$ for all $H$ consecutive starts to agree at one time. The finite estimates count both the split windows and the extra distinct endpoints. They apply to both maps.
* [First entry with a moving threshold](limits/README.md) gives a limiting law $\nu_M$ on first landing values, including the possibility of no entry. For starts in $[1,X]$ and any threshold schedule $M=M(X)$, the total variation distance to $\nu_M$ tends to zero exactly when $M=o(X)$. The all-time minimum and forward component also have limiting probability distributions.
* [Randomness after first entry](limits/Information.md) gives an exact threshold for the next $k$ shortcut parity bits to approach independent fair bits, even after observing the last $j$ ternary digits of the landing and its position relative to $B$ cuts. For $B,k\ge1$, uniformity over the cuts holds exactly when $B3^j2^k=o(M)$. The result covers both first entries from any finite sample size $X\ge M$ and their limiting law.
* [Comparing different scales](bridge/README.md) couples trajectories whose starts vary by factors near $(4/3)^k$. Every test bounded between zero and one that stays constant along the trajectory above a threshold $M$ has asymptotically equal sample averages across a growing range of scales. At parameter $Q$ this holds for $M\le2^{Q^4}$ and $2^{8Q^4}\le Y\le X\le 2^{Q^3+1}Y$.
* [Synchronized mergers](mergers/README.md) proves that $O(\log N\log\log N)$ steps suffice to leave at most $O(N^h/(1+\log N)^{3/2})$ different endpoints when all $N$ consecutive starts advance together. This holds for both maps and even for pairs of shortcut endpoints and odd counts. After $r$ passes of $m$ shortcut steps from an interval of length $2^m$ the exponent is at most $h+(1-h)(48/53)^r$.
* [Advancing all starts in an interval](moments/README.md) proves that after $\lfloor m^2/24\rfloor$ shortcut steps from every value in any interval of length $2^m$, at most $O(2^{hm}/(m+8)^{3/2})$ different endpoints remain. It also proves convergence of weighted sums for ordinary backward gains up to and including base $2^{1-h}\approx1.03529684$. Exchange at base 2 would imply boundedness.
* [Parity words and local minima](complexity/README.md) proves that the number of local minima on any sufficiently long primitive shortcut cycle exceeds any fixed multiple of the logarithm of its length. This extends to descriptions by periodic segments with growing periods, for both the shortcut and ordinary steps. The same analysis bounds the maximum height and number of distinct parity words. See the [unconditional theorems](complexity/Conclusions.lean).
* [Backward reachability and forward excursions](reachability/README.md) studies how often a target has a much smaller ancestor. It proves existence and bounds for natural densities, exact past–future independence for the shortcut map, and a conditional route to boundedness by interchanging a limit and a weighted sum. It also counts starts that avoid every smaller orbit through a logarithmic time.
* [An inverse square law](asymptotics/README.md) gives the limiting density of targets with an ancestor smaller by a factor of at least $r$, as $r$ grows. For the shortcut it is asymptotic to $\kappa/r^2$ with a strictly positive constant. The ordinary step has coefficient $5\kappa/2$. The height limit is taken first. The proof also determines the limiting probabilities of specified incoming parity words.
* [Shortest paths and growing thresholds](lengths/README.md) proves a Gaussian law for the least number of shortcut steps needed to reach a marked target. The inverse square law holds as $r$ and $N$ grow together when $N\ge r^{40}$. The proof also shows that a count of fewer than $h$ marked targets below $h\cdot 4^h$ at gain $2^h$, for arbitrarily large integers $h$, would rule out unbounded positive trajectories.
* [Concentration modulo powers of three](spectrum/README.md) computes the sharp exponent for the number of residue classes needed to carry most of the limiting high-gain distribution. It is $4\log(4)/(3\log(3))-1$, approximately 0.68248.
* [A decreasing rational test for boundedness](transport/README.md) turns the ternary distribution into finite rational numbers whose limit is zero precisely when every trajectory is bounded. It also proves decay at any fixed position and includes [numerical enclosures](transport/enclosures.csv) through precision 16.
* [Dyadic shells](shells/README.md) gives another rational sequence from the same probabilities. Its convergence to any real number is equivalent to boundedness. An unbounded trajectory would prevent the sequence from concentrating in any sufficiently narrow interval over long stretches.

Each linked collection includes its own replay and axiom reports. The six shared and supporting modules below can also be checked separately.

## Individual trajectory estimates

* **Sparse.lean** proves `visits_bound`. For any start x, the number of
  distinct shortcut states ever visited below 2^k is at most
  7·(85/44)^k. The implied exponent is log₂(85/44) ≈ 0.949959318.
  The orbit may include a transient part and a cycle.
* **Summability.lean** bounds the sum of y^(−s) over any finite selection
  of distinct visited states y ≥ 2^k, whenever 2^s > 85/44 and s ≥ 0.
  On every nonrepeating positive shortcut orbit the infinite series
  converges even for s = 19/20.
* **LogLaw.lean** proves a uniform finite bound on multiplicative error.
  Write b = 6 for ordinary Collatz, b = 3 for the shortcut and J(t)
  for the number of odd inputs in the first t steps. If the inputs
  are distinct and at least 2^k, then
  0 ≤ log(x_t·2^t / (x_0·b^J(t))) ≤ (1190/9)·(85/88)^k.
  On a positive nonrepeating orbit x_t·2^t/b^J(t) converges to a
  finite limit at least x_0.
* **BenfordLaw.lean** proves uniform distribution of log_b(x_t) modulo 1
  in the continuous-test-function sense. `Dynamics.uniform_benford`
  is uniform over *all* finite positive trajectories with distinct inputs
  and sufficiently many steps. `benford_ordinary` and `benford_shortcut`
  specialize to nonrepeating orbits. `Dynamics.weyl_finite` gives a
  length-independent bound for each nonzero Fourier mode.
* **MergeBarrier.lean** and **UnitBarrier.lean** give explicit obstructions
  to a bounded search for a smaller integer in the same orbit.
  Suppose 2^d divides x+1 and 3^b divides x or x−1. For every m<x
  and p<2d, equality C^q(m) = C^p(x) requires q > p+2b, where C is
  ordinary Collatz. Each d ≥ 2 gives two progressions of such starts
  with b=d and common difference 6^d. Each has a representative
  1<x<6^d. One progression is coprime to 6.

## Proof outline

Pairing even and odd inputs on a complete dyadic interval gives the exact
total (19/7)^t of weights (12/7)^J(t). If a shortcut start below 2^(k+1)
fails to reach below 2^k at step k+1, its parity weight must be large.
A second ingredient is that any finite subset of a single deterministic
orbit loses at most t distinct values under t iterations. At one step
remove a state whose first hitting time is latest. A collision among
the remaining states would produce an earlier hit of that removed state.
These facts give the dyadic recurrence and a geometric bound on power sums.

Each ordinary step adds −log(2) to the logarithm, plus log(6) at odd
inputs and an error at most 1/(3x). For shortcut steps the same formula
uses log(3). The errors sum uniformly on simple paths. Thus Fourier modes
evolve by a fixed rotation with bounded accumulated perturbations.
The rotation has infinite order by unique divisibility of powers of 2
and 3. Summing the perturbed geometric recurrence and using density of
trigonometric polynomials on the circle gives the distribution result.

For the obstruction, the start x is forced to have d initial odd
shortcut departures. A proposed smaller arm merging after t≤d of them
has more than t odd inputs. Write its excess odd count as e and its
excess length as k. If x=3^e·U+r, comparison of the sharp affine
envelopes forces that smaller start to be 2^k·U+z with 0<z≤r.
For r=0 this is impossible. For r=1 the first k parities must be those
of the shortcut orbit 1,2,1,2,…, which makes the required endpoint
impossible. Chinese remaindering supplies the progressions.

## Scope and verification

The distribution theorem is conditional on distinct inputs. It does not
force the frequency of odd steps that would be needed for convergence.
The obstruction leaves longer and later mergers possible. Neither result
is a verified Frontier solution. No novelty claim is made.

The proofs target Lean 4.33.1 in the Frontier checkout at
`d804db3611549231fc27028f56ed708970a92204`. Follow [the repository setup](../../../AGENTS.md),
then run from the repository root.

```sh
(cd lean && lake build FormalConjectures.Wikipedia.CollatzConjecture)
python3 research/calculations/collatz/replay.py
```

The script compiles the six modules in a fresh temporary output
directory, checks all printed dependencies in [Audit.lean](Audit.lean)
against the standard Lean axioms and imports the proofs together.
An existing pinned checkout can be selected with `FRONTIER_ROOT`.
See [the recorded output](checked.txt).

Work by OpenAI GPT-6 in the Collatz convergence research track, using
Lean, Mathlib, shell tools and exploratory Python/C++ computations.
Background consulted includes the upstream
[Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/CollatzConjecture.lean)
and Rahil Banthia's [descent notes](https://github.com/anotb/collatz-density-local/blob/main/Level/Descent/README.md)
on parity weights and rare trajectories. For related work on terminating
paths see the [weak residue formalization](https://github.com/antidepersonalizationer/collatz-weak-residue-conjecture-lean).
No theorem from those external developments is used as an assumption.
