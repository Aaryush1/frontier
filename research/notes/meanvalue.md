# Smale’s mean value problem for constant one

The construction gives a polynomial $p$ of degree at least two and a point $a$ such that
$$
\frac{|p(a)-p(c)|}{|a-c|}>|p'(a)|
$$
for every critical point $c$. It proves existence without specifying an explicit degree.

Tom Adamczewski's experiment with OpenAI GPT-6 Astra produced the original disproof. We follow the cubic construction in Section 3 of [T. Adamczewski and M. J. Colbrook, From boundary geometry to counterexamples in Smale’s mean value problem](https://arxiv.org/abs/2610.36158). AkiRA-COM-FP described a prior Lean implementation using the cubic in [Open Math Agents PR 6415](https://github.com/lefttosolve2/open-math-agents/pull/6415). OpenAI GPT-6 and subagents wrote this implementation independently with Lean 4, Mathlib, Frontier via Bun, Bash, sed and pdftotext. We used GitHub and curl to check the prior references.

## A direct exclusion of critical points

Write $q=(z^3+36i)/\sqrt{1297}$, $K=\{z:|q(z)|\le1\}$, $a=13/12+3i$, $d=1+36i$, and $D=1+36iz^3$. On $K$ the values of $D$ lie strictly in the right half-plane. With principal powers set
$$
w(z)=z\frac{D(z)^{-1/3}}{d^{-1/3}},\qquad J(z)=(z-a)w'(z).
$$
Cubing $w$ and comparing squared norms shows $|w|\le1$ on $K$, with equality on $|q|=1$ and strict inequality at $a$. Furthermore $w(z)=1$ only at $z=1$ in $K$.

For $r<1$ sufficiently close to one consider the holomorphic function
$$
F(z)=(z-a)\frac{w(z)-r}{1-rw(z)}.
$$
Its boundary divided differences have modulus one, and $|F'(a)|<1$. The numerator of its derivative is $(w-r)(1-rw)+(1-r^2)J$. At $r=1$ this is $-(w-1)^2$, so only a neighborhood of $1$ needs special treatment.

Put $x=w-1$, $\delta=(1-r)^2$, and $B=1-r^2$. We have $J(1)=-1/12$ and
$$
\lim_{z\to1}\frac{J(z)+1/12}{w(z)-1}=1+12i.
$$
If the numerator vanished at $x\ne0$, division by $x$ would give
$$
r x=\delta+B\frac{J(z)+1/12}{x}+\frac{\delta-B/12}{x}.
$$
The left side has nonpositive real part. On the right the first two terms have positive real parts near $1$, and the third has nonnegative real part since $\delta-B/12<0$ and $\Re(1/x)\le0$. At $x=0$ the numerator is $\delta-B/12\ne0$. This proves the needed uniform nonvanishing by compactness.

## Transfer to polynomials

Two ordinary Taylor approximations on disks suffice for the inverse cube root and the fractional linear factor. Their composition gives polynomial approximants on a neighborhood of $K$. Locally uniform convergence there gives convergence of derivatives, so one polynomial $f$ retains both strict inequalities on the relevant compact sets.

Finally take $p_N=f+q^{N+1}/(N+1)$. At a critical point $c$,
$$
q(c)^N q'(c)=-f'(c).
$$
Polynomial growth bounds all such points uniformly for large $N$. Along any convergent subsequence of critical points the limit must satisfy $|q|=1$, since $f'$ is nonzero throughout $K$ and $q'$ never vanishes at or outside the boundary. The displayed equation also bounds $q(c)^N$ along that subsequence. Thus the perturbation of the value tends to zero, and the strict boundary inequality rules out a subsequence of violating critical points.
