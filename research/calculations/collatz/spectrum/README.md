# How many ternary classes carry the high-gain law?

Mark a target $y<N$ if some shortcut Collatz trajectory hits it from a starting integer $m$ with $rm<y$. Each target contributes once. At any fixed ternary precision $k$, sample from the marked targets and record $y\bmod 3^k$. First let $N$ and then $r$ tend to infinity. The [asymptotics chapter](../asymptotics/README.md) proves that the resulting distribution $\mu_k$ exists and has rational weights.

The limiting distributions concentrate on an exponentially small fraction of the available classes. Their sharp covering threshold is

$$d=\frac{4\log 4}{3\log 3}-1\approx 0.68248.$$

* For every $s<d$, every sequence of sets $A_k$ containing at most $3^{sk}$ classes eventually has $\mu_k(A_k)\to0$.
* For every $s>d$, there exist sets $A_k$ with at most $3^{sk}$ classes eventually and $\mu_k(A_k)\to1$.
* Sample $a$ from $\mu_k$. For each $\varepsilon>0$, with probability tending to one,
  $$3^{-(d+\varepsilon)k}<\mu_k(\{a\})<3^{-(d-\varepsilon)k}.$$

The third statement gives dimension **in probability**. All three statements are proved together as `CollatzVisits.Scales.ternary_dimension` in [TernarySpectrum.lean](TernarySpectrum.lean). They take the precision limit last. No assertion about a particular trajectory follows from sampling in this order. The Collatz conjecture remains open.

## Proof guide

### From arriving words to endpoint residues

For each binary class $a\bmod 2^t$, consider a qualifying path whose state at the beginning of the last $t$ steps belongs to that class. Write $q=q(a)$ for the number of odd inputs on those $t$ steps. All marked targets admit such a final block once $r>2^t$. The limiting mass assigned to this class is $w_a=3^q/4^t$ by the earlier `final_block_law`. The sum of the weights is one.

The block maps $2^t n+a$ to $3^q n+T^t(a)$. If $q\ge k$, it fixes the terminal residue modulo $3^k$. To bound $\mu_k(A)$ above, it is enough to sum the weights of any collection of classes covering every successful incoming block ending in $A$. See `cover_weight`. Applying this to the complement gives a lower bound.

### Concentration in the odd count and affine error

Pair each class modulo $2^t$ with its other lift modulo $2^{t+1}$. The last step is even on one lift and odd on the other. Expanding the square in `exact_variance` gives

$$\sum_a w_a(4q(a)-3t)^2=3t.$$

Let $D>0$ be integral with $4k+D\le3t\le4k+3D$. Outside a set of weight at most $3t/D^2$ we have $k\le q\le k+D$. In particular, the image of all words with $q\ge k$ carries mass at least $1-3t/D^2$. Every such word has weight at least $3^k/4^t$, so this image has at most $4^t/3^k$ classes.

For the opposite bound, consider the integer error
$$E_a=2^tT^t(a)-3^q a.$$
The [counting argument](../reachability/Counting.lean) gives $\sum_a 4E_a=t4^t$. Thus deleting words with $E_a\ge t(t+1)3^q$ costs at most $1/[4(t+1)]$ of the weight for $t>0$. See `largeError_weight`.

### Recovering the input

For remaining words with $k\le q\le k+D$, record the triple
$$(q,\ T^t(a)\bmod 3^k,\ \lfloor E_a/3^k\rfloor).$$
It determines the input class. Indeed the middle component fixes $E_a\bmod3^k$, so the last component recovers $E_a$ exactly. Reducing $3^q a+E_a=2^tT^t(a)$ modulo $2^t$ then recovers $a$, since $3^q$ is odd. This is `encoding_injective`.

There are at most $t+1$ choices for $q$ and $t(t+1)3^D$ choices for the last component. The weight of each surviving word is at most $3^{k+D}/4^t$. We obtain the finite estimate `cylinder_law_bound`

$$\mu_k(A)\le\frac{3t}{D^2}+\frac1{4(t+1)}
  + |A|\, t(t+1)^2 \frac{3^{k+2D}}{4^t}.$$

### Reading off the exponent

For a fixed large integer $u$, use $D=\lfloor k/u\rfloor+3$ and $t=\lfloor(4k+2D)/3\rfloor$. The exceptional mass tends to zero. The leading count $4^t/3^k$ has exponential rate within $O(1/u)$ of $H=(4/3)\log4-\log3$. The finite estimates on both sides can therefore separate every exponent strictly above or below $H$. See `capture_above` and `vanish_below`.

Finally, the classes with weight at least $e^{-Lk}$ have cardinality at most $e^{Lk}$. Their joint mass tends to zero for $L<H$. For $L>H$, choose a covering exponent between $H$ and $L$. The classes in the cover with mass at most $e^{-Lk}$ have vanishing total weight, as does the complement of the cover. This proves `cell_dimension` with $d=H/\log3$.

## Reproduction

From this directory, use the pinned Frontier workspace after building `FormalConjectures.Wikipedia.CollatzConjecture`.

```sh
FRONTIER_ROOT=/path/to/frontier python3 replay.py
```

The script assembles a fresh temporary output directory, builds the dependencies and this chapter, and checks the printed axiom reports. Set `COLLATZ_CORE`, `REACHABILITY_ROOT` and `ASYMPTOTICS_ROOT` if the dependencies live elsewhere. `LEAN_JOB` optionally names a serialization wrapper. [checked.txt](checked.txt) records the replay.

OpenAI GPT-6 produced this work using Lean 4.33.1, Mathlib, Python and shell tools, building on the Collatz counting and asymptotics chapters. No claim of priority is made. The verification is direct Lean checking of these results, with no Frontier verdict on the full conjecture.
