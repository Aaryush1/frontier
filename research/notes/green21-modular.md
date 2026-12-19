# Eight variables suffice in the modular Fox–Kleitman problem

Fix a number of colours $r$. For some prime $p$ and $a,b\in\mathbb F_p$, take two copies of each pair

$$ (a-1,-a),\qquad (b-1,-b). $$

No nonempty subsum of these eight coefficients vanishes. Yet every $r$-colouring of the nonzero residues admits a monochromatic zero of the linear form. Lifting each coefficient to an integer representative gives a counterexample to the conjecture in [Green 21, modular variant](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/GreensOpenProblems/21.lean#L121).

The proof adapts the method of [Lynn Hughes](https://github.com/LynnAnalytics/Green21-Palomar) for Rado’s boundedness conjecture with 32 integer variables. The ideas of generic dilations, box kernels, spectral detection, compression and a fixed point for the frequency weights come from that work. Here two dilations suffice, and a one-sided application of Cauchy–Schwarz lets us use two copies per pair. We make no assertion of optimality or of an eight-variable result over the integers.

## Locating a large Fourier response

Suppose the colouring avoids the equation. For a probability vector $P$ on the frequencies put
$$
g(x)=\sum_t P(t)(1-\Re e_p(tx)),\qquad
w(x)=(1-g(x)/(4L^2))^{L^3},\qquad W=\sum_x w(x)^2 .
$$
Normalize $w$ by $\sqrt{p W}$ so that its unnormalized Fourier transform has squared norm one. Restrict to a colour carrying a positive fraction of $W$ and write $F$ for the resulting transform. The prime can be taken large enough for the single omitted residue $0$ to have negligible mass.

For an auxiliary integer $N$ sufficiently large in terms of $L$, call a frequency heavy if $P(t)>1/N$. Truncate the oscillatory terms at the light frequencies, then approximate the power by a product of $L^3$ independently sampled factors. Parseval controls the truncation error and the second moment controls the sampling error. For some sample, a positive fraction $\gamma$ of the Fourier mass of $F$ lies among signed sums of these sampled heavy frequencies. Here $\gamma$ depends only on $r$.

Let $K$ count differences in a box built on the sample. Orthogonality and avoidance imply
$$
\sum_t C_a(t)^2 C_b(t)^2=0,\qquad
C_j(t)=\sum_v K(v) F((j-1)t-v)\overline{F(jt-v)}.
$$
Write $D_j(t)$ for the same sum with the second Fourier argument replaced by the first, and set
$$
M_j(t)=\sum_v K(v)^2 |F((j-1)t-v)|^2 .
$$
Both squared magnitudes are at most $M_j(t)$. If neither translate $jt$ nor $(j-1)t$ sees more than $\delta$ Fourier mass in its surrounding short sums, both bounds improve to $\delta M_j(t)$. Here the first Cauchy–Schwarz factor absorbs all of $K$, and the other only needs mass on its support. Alternatively, if translation by $t$ moves $F$ by at most $\delta$ in norm, the difference of the two squares has magnitude at most $2\delta M_j(t)$.

A Gram matrix estimate bounds $\sum_t M_a(t)M_b(t)$ by $\sum_t K((a-1)t)^2 K((b-1)t)^2$. Box growth supplies two consecutive scales where the latter volume increases by at most a factor two. The mass on the sample makes $\sum_t D_a(t)^2D_b(t)^2$ at least $\gamma^4$ times the smaller volume. Taking $\delta=\gamma^4/512$, the zero identity therefore forces a frequency $t$ that moves $F$ by more than $\delta$ and sees mass for both pairs. Either translate is allowed in each pair.

## Compressing the detected frequencies

The detection inequalities are open in $P$. A cubical covering argument gives a probability vector all of whose positive coordinates are detected. The proof uses cochains over $\mathbb F_2$ on a periodic grid to obtain the required fixed point.

A greedy packing across all colours gives at most $B=B(r)$ offsets. Both $at$ and $bt$ for a heavy $t$ are short signed sums of the heavy frequencies and these offsets. If detection was at $(a-1)t$, add $t$ itself, and similarly for $b$.

Choose $a,b$ through an ultraproduct of prime fields in which they become algebraically independent in characteristic zero. In particular no nonempty subsum of the row vanishes. Let $U$ be the rational span of the at most $N$ heavy frequencies. The map
$$
x\mapsto (a^i x\bmod U)_{0\le i\le B}
$$
is injective. Otherwise a nonzero kernel element gives $(B+1)(N+1)$ independent vectors $a^i b^j x$ for $0\le j\le N$, all spanned by the heavy frequencies and the first $N+1$ multiples by powers of $b$ of the offsets. There are only $N+B(N+1)$ such generators.

Iterating the short relations and applying a linear left inverse compresses the heavy frequencies into $B(B+1)^2$ generators with lengths polynomial in $L$ for fixed $r$. This finite assertion transfers back to prime fields. On allowing division by $a$ or $a-1$, the whole support of $P$ has the same type of description.

## Contradiction

Pigeonholing simultaneous phases gives a Bohr set of size at least $p/A(L)$ on which $w\ge 1/2$, with $A$ a polynomial for fixed $r$. Hence $p\le 4 W A(L)$. On the other hand, averaging the squared Fourier translation distances against $P$ gives
$$
\delta^2 W\le 2\sum_x w(x)^2 g(x).
$$
Where $g\le\delta^2/4$ the contribution is at most $\delta^2 W/2$. Elsewhere $w\le \exp(-\delta^2 L/16)$, so $\delta^2\le 32 A(L)\exp(-\delta^2 L/16)$. Choosing $L$ large in terms of $r$ gives the contradiction. The order of choices is $r,B,L,N$, followed by the prime and its two dilations.
