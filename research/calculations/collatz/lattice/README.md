# Affine walk criteria for Collatz and an expansion by cycle rates

Consider all length-$k$ words of two operations on rational numbers. From $r=0$, apply either $r\mapsto r/2$ or $r\mapsto(3r+1)/2$ at each step. There is no parity condition on the choice. Give the second operation probability $3/4$ independently at each step.

The two expectations below separate unbounded trajectories from cycles. The second one recovers the set of all positive logarithmic growth rates contributed by nontrivial cycles, including any hidden below the largest rate. The proofs establish criteria and asymptotics. Whether either obstruction exists remains open.

## Computing the scores

Write $w\subseteq\{0,\ldots,k-1\}$ for the positions of the second operation, $q=|w|$, $d=3^q$, and $b/2^k$ for the final rational value. At step $j$ the numerator either stays the same or becomes $3b+2^j$. Let $L$ be the unique integer in $[1,d]$ with $2^k L\equiv b\bmod d$. This includes $L=1$ for $d=1$. Define

$$
G=\frac{2^k L}{2^k L-b},\qquad
U(k)=\mathbf E\frac{d}{L^2},\qquad
V(k)=\mathbf E\left[\mathbf1_{L>2}\frac{d}{L^2}G^4\right].
$$

Each word has probability $d/4^k$. Always $2^k L>b$. All inputs to these formulas are obtained from the word by rational arithmetic. The auxiliary Python program [walk.py](walk.py) computes exact rational sums and rounds only for display. Its enumeration costs at least $2^k$ operations. For instance the first twelve levels give $V(10)\approx 0.0761559$ and $V(12)\approx 0.0390919$. At $k=0,1$ the value is exactly zero. Small values or occasional zeros do not settle the limit.

## Two limits

Write $C$ for the ordinary Collatz step and $T$ for the shortcut step that includes the forced halving after an odd input.

| Dynamical hypothesis | Limit of $U(k)$ | Limit of $V(k)$ |
| --- | --- | --- |
| Every positive start reaches 1 | 0 | 0 |
| An unbounded trajectory exists and the only positive shortcut cycle is $\{1,2\}$ | Positive finite | Positive finite |
| A positive shortcut cycle outside $\{1,2\}$ exists | Positive finite exactly when an unbounded trajectory also exists, otherwise 0 | $+\infty$ with positive exponential rate |

In particular, [LatticeLimit.lean](LatticeLimit.lean) proves the equivalence

$$
\lim_{k\to\infty}V(k)=0
\quad\Longleftrightarrow\quad
\forall x\in\mathbb N_{>0}\ \exists j\ge0,\ C^j(x)=1.
$$

The theorem is named **V_zero_iff** in namespace CollatzLattice. The ordinary-step bridge and the two exhaustive ways convergence can fail are in [LatticeBridge.lean](LatticeBridge.lean).

### Pure integer tests

* A given $y>0$ belongs to a shortcut cycle if and only if some word at some level has $L=y$ and $2^{256}(2^k L-b)<2^kL$. In particular any word with that strict inequality and $L>2$ would certify a nontrivial cycle. See [LatticeCycles.lean](LatticeCycles.lean).
* All trajectories are bounded if and only if for each $R\in\mathbb N$ there is a level $k$ at which **every** word satisfies $R3^q\le2^kL$. In the bounded case every sufficiently large level works for fixed $R$. See [LatticeInteger.lean](LatticeInteger.lean), including **integer_criterion** combining both tests for full convergence.

## Why the distribution sees each trajectory

Each $x\in[1,2^k]$ has a word consisting of the parities of its first $k$ shortcut inputs. Its affine identity is
$$
2^k T^k x= d x+b.
$$
Two such starts with the same word agree modulo $2^k$ and hence coincide. Counting proves a bijection. Also, if $x\le 2^k A$ then $T^k x\le dA$, by induction on $k$ with the first step split by parity. Consequently $L=T^k x$ for the corresponding word. These are [LatticeWords.lean](LatticeWords.lean), in particular **word_image** and **residue_code**.

For the input correction $f(n)=0$ when even and $f(n)=\log(1+1/(3n))$ when odd let
$$
E_k(x)=\sum_{j=0}^{k-1} f(T^j x).
$$

The logarithmic orbit identity gives $G=\exp E_k(x)$, $2^k L/d=x G$. Hence the two scores can equally be evaluated as
$$
U(k)=\sum_{x=1}^{2^k} \frac{\exp(-2E_k(x))}{x^2},
\qquad
V(k)=\sum_{1\le x\le 2^k,\ T^k x>2} \frac{\exp(2E_k(x))}{x^2}.
$$

See [LatticeCost.lean](LatticeCost.lean). The common [LogLaw.lean](../LogLaw.lean) bound gives $E_k(x)\le133$ for every prefix with the $k$ inputs distinct. Thus for an unbounded trajectory $E_k$ has a finite limit. For an eventually periodic trajectory it tends to infinity because $E_p(y)=\log(2^p/3^q)>0$ on a positive cycle of length $p$. This proves the cycle test since $\exp(133)<2^{256}$. In the reverse direction any trajectory with a repeat in the input list has already entered its cycle by the output time. The bounds by constant multiples of $1/x^2$ on simple prefixes justify dominated convergence in the limit statements.

## Recovering each cycle rate

Let $\mathcal A$ consist of the numbers
$$
a=\frac1p\log\frac{2^p}{3^q}
$$
where $T^p y=y$, $p>0$, $y>2$, and $q$ is the number of odd inputs during the cycle. Taking a least period shows $0<pa\le133$, so only finitely many rates exceed any fixed positive threshold. Put $\lambda=\max(\{0\}\cup\mathcal A)$. Then

$$
\lim_{k\to\infty}\frac{\log(1+V(k))}{k}=2\lambda.
$$

[LatticeRates.lean](LatticeRates.lean) and [LatticePressure.lean](LatticePressure.lean) prove this by erasing loops in a trajectory prefix for the upper bound and using one realizing cycle for the lower bound.

In fact there is a periodic coefficient $L_a(k)$ for each $a>0$, strictly positive for $a\in\mathcal A$ and identically zero otherwise. For fixed $k$ the series below is summable and

$$
V(k)=\sum_{a\in\mathcal A}\exp(2ak)L_a(k)
       +\sum_{\substack{x>0\\\text{trajectory unbounded}}}
         \frac{\exp(2E_\infty(x))}{x^2}+o(1).
$$

Even if the first sum grows exponentially the error here tends to zero in absolute size. To recover the coefficient for any given $a>0$, subtract the **finite** list of contributions at larger rates. Then
$$
\exp(-2ak)\left(V(k)-\sum_{t>a,\ t\in\mathcal A}\exp(2tk)L_t(k)\right)-L_a(k)
\longrightarrow 0.
$$
In particular the normalized remainder converges to the corresponding coefficient along each fixed period class.

The construction and proof split into four parts.

1. [LatticeProfile.lean](LatticeProfile.lean) considers each start entering a nontrivial cycle, with entry time $i$ and least cycle period $p$. Continue $E_k$ backwards as a linear function of slope $a$ plus a periodic part. Concretely the continuation is $E_{pi+k}-i p a$. It agrees exactly from entry onwards, and before entry is at most $E_i\le133$. The associated coefficient is positive, $p$-periodic and bounded by $\exp(532)/x^2$.
2. [LatticeExpansion.lean](LatticeExpansion.lean) subtracts the series of these continued weights over all starts. For each fixed $x$ the residual term eventually vanishes unless the trajectory is unbounded. When $x>2^k$ and the actual cut omits the start, the continuation is bounded by $\exp(532)x^{-3/2}$ since $a\le1/9$ and $\exp(2ka)\le\sqrt{2^k}$. This gives summable domination for the residual.
3. [LatticeSpectrum.lean](LatticeSpectrum.lean) groups by $a$. For a fixed $a>0$ all relevant periods divide one common integer by $pa\le133$. Summing their coefficients preserves periodicity and positivity. The theorem **spectral_expansion** uses an indexed sum over all real rates, with zero coefficient for every unrealized rate.
4. [LatticeRecover.lean](LatticeRecover.lean) uses the gap below any fixed $a>0$. Pick $b<a$ above all rates strictly below $a$. The entire contribution of those smaller rates is at most $\exp(2kb+532)\sum_{x>0}x^{-2}$. This proves **recovery**.

## A remaining analytic target

Consider a different sum using only the odd-letter count and the residue,

$$
M_s(k)=\sum_{w\subseteq[0,k)} \frac{(3^q/2^k)^{1+s}}{L},\qquad s>0.
$$

For $s=1$ this is $\mathbf E[d/L]$ under the same probabilities as above. By [LatticeMoments.lean](LatticeMoments.lean), even a single unbounded trajectory would force

$$
\sum_k M_s(k)^{-19/(20s)}<\infty
\quad\text{for every }s>0.
$$

Indeed its term is eventually at least $(T^k x)^s/(x\exp(133))^{1+s}$, and [Summability.lean](../Summability.lean) gives convergence of reciprocal powers at exponent $19/20$. Thus a bound $M_s(k)=O(k^{20s/19})$ for **any one** positive $s$ would exclude escape. This bound has not been proved. It would still leave the cycle obstruction.

## Replay

With Frontier's pinned Lean project and dependencies installed and the common source files one directory above this folder, run the following from this directory.

~~~sh
python3 replay.py
python3 walk.py 12
~~~

Set FRONTIER_ROOT to the directory containing the Lean project subdirectory named lean if replaying outside the research tree. COLLATZ_CORE overrides the common source path. LEAN_JOB optionally prefixes each Lean compilation with a job guard. The replay checks source modules in a fresh temporary directory, treats warnings as errors, and requires every axiom report from [AuditLattice.lean](AuditLattice.lean) to use only the standard Lean axioms. The log with SHA-256 digests is [checked.txt](checked.txt). The Python examples are separate from the proof.

The common dependencies import the pinned FormalConjectures Collatz statement for the step function. No proof here relies on the unproved statement. These are independent Lean checks of the displayed results and leave the original Frontier problem open.
