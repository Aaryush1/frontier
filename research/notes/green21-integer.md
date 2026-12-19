# Twelve variables suffice in Rado’s boundedness problem

For every $M$, the Lean theorem `FK.unbounded_12` constructs a homogeneous integer equation in twelve variables, with no nonempty vanishing subsum of coefficients, whose least number of colours for avoiding monochromatic solutions in positive integers exceeds $M$. This disproves [Green 21](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/GreensOpenProblems/21.lean#L78).

The method builds on [Lynn Hughes’ 32-variable counterexample](https://github.com/LynnAnalytics/Green21-Palomar). Generic dilations, localization, detection by box kernels, a fixed point for frequency weights and a separation of scales come from that work. The one-sided detection estimate is shared with our [eight-variable modular proof](green21-modular.md). The integer argument needs an extra pair of coefficients to control rational frequencies and small real errors. We make no claim of optimality.

## The row

Take $a$ large, $H=a^a$ and $c=(H^H)!$. For each of
$$
j=1+c^2,\quad ca,\quad cH
$$
use two copies of the pair $(j-c,-j)$. A zero subsum must use the two entries of the first type equally often, by reduction modulo $c$. After dividing by $c$, the remaining relation has the form $k+u a+vH=0$ with $|k|\le6$, $|u|,|v|\le2$. Taking $a\ge10$ and $H\ge4a$ gives $k=u=v=0$. The term $-k$ counts the first entries used, so the subsum is empty.

Work modulo $m=qn$, where $q=256c^2$ and $n=c^c$. An avoiding colouring of the positive integers gives one of $[-n,n]$ with zero excluded, by recording the sign and the colour of the absolute value. Coefficient bounds ensure that every modular zero in this interval lifts to an integer zero. A standard colouring by the unit digit modulo a large prime proves the minimum in the definition of `minColours` exists.

## Localizing and detecting frequencies

Identify a frequency $t$ with $t/m$ on the circle. For $L$ large, set $T=L^3$. Write $e_m(t)=\exp(2\pi i t/m)$. Use the cutoff
$$
\phi(x)=\left|\frac1{16q}\sum_{j=0}^{16q-1}e_m(jx)\right|^{2T}.
$$
It is at least $1/2$ for $|x|\le n/(1024T)$, its squared norm is at most $n$, and at most $n16^{-2T}$ of that squared norm lies outside $[-n,n]$. Its Fourier support has radius $Q=16Tq$, and the support of $\widehat{\phi^2}$ has radius $2Q$. The latter fact bounds light-frequency errors without a separate estimate for character sums on intervals.

Given frequency weights $P(t)\ge0$ summing to one, set
$$
g(x)=\sum_t P(t)(1-\Re e_m(tx)),\qquad
w(x)=\phi(x)(1-g(x)/(4L^2))^T.
$$
Call a frequency heavy if its $2Q$-neighbourhood has $P$-mass greater than $1/N$. Expanding the squared error with weight $\phi^2$ bounds the contribution from light frequencies by $n/N$ before taking the power. Sample $T$ independent frequencies from $P$. The second-moment bound for the product gives a sample such that signed sums of its heavy entries, thickened by $Q$, capture a positive fraction of the Fourier mass of a large weighted colour class. Choose $N$ after $L$.

For the normalized Fourier transform $F$ of that class, set
$$
C_j(t)=\sum_v K(v) F((j-c)t-v)\overline{F(jt-v)}.
$$
By orthogonality, avoidance implies $\sum_t\prod_j C_j(t)^2=0$. If translation by $ct$ moves $F$ little, replacing the second Fourier argument by the first has small error. Otherwise, if both translates for some pair see little local mass, Cauchy–Schwarz makes the squared contribution small. Absorbing $K$ entirely into one factor permits either of the two translates to serve as the detection. This is where using two copies of each pair suffices.

The kernel counts differences in a box with one extra interval coordinate. Decomposing a large box into translates of the base interval and applying a Gram matrix inequality bounds the growth of $\sum_t\prod_j K((j-c)t)^2$ uniformly in $m,q$. Two consecutive scales of comparable volume then supply a detected frequency $z=ct$ with a large Fourier translation distance and a detection for each of the three pairs.

The detection conditions are open in $P$. A cubical covering lemma, proved using cochains over $\mathbb F_2$ on a grid, gives a $P$ all of whose positive coordinates are detected. Packing the heavy neighbourhoods gives at most $N+1$ representatives from the support. A second packing argument handles all the colours together and gives $B$ additional offsets, with $B$ depending only on the number of colours.

## Why three pairs suffice

Write $u$ for the representatives. Each of $a u_i,H u_i$ is a short signed sum of representatives and offsets, up to an error polynomial in $L$ times $1/n$ on the circle. Here one can add back $u_i$ if the detected translate is shifted by $u_i$.

Use the hyperreal field along the sequence $a=(k+10)^{k+10}$. For an infinite scale $b$, let $R_b$ consist of rational sequences with denominator at most $b^{O(1)}$, and $E_b$ of sequences of size $b^{O(1)}/n$. Take a linear projection $J$ with kernel $R_H+E_H$ over the field of rationals with numerator and denominator at most $H^{O(1)}$. The relations for $a,H$ become exact after applying $J$.

Let $U$ be the rational span of the $J u_i$. As in the modular argument, the map
$$
x\longmapsto (a^i x \bmod U)_{0\le i\le B}
$$
is injective. A nonzero kernel element would produce $(B+1)(N+2)$ independent vectors $a^iH^j x$ with $0\le j\le N+1$ in a space of dimension at most $N+1+B(N+2)$. Independence follows from the separation of the growth rates of $a,H$. A linear left inverse gives a bounded number of generators with word length polynomial in $L$. In particular, $Jz$ is packed for every detected $z$, since one of $az,(a-1)z$ is observed.

Now let $x$ denote the detected translate for $j=1+c^2$. For $s\in\{0,1\}$ put $D=1+c(c-s)$. Then
$$
D z-c x\in\mathbb Z^*,
$$
and $Jx$ is also packed. Take a second projection $P_0$ fixing $R_c$ and killing $E_c$, linear over the field at scale $c$. Write $x=Jx+r_x+e_x$ and $z=Jz+r_z+e_z$, with $r\in R_H$ and $e\in E_H$. Since $c$ clears all the denominators in $R_H$,
$$
P_0 z\equiv cP_0Jx-c(c-s)P_0Jz\pmod{\mathbb Z^*}.
$$
Meanwhile
$$
(1-P_0)z=\frac cD(1-P_0)Jx+\frac cD e_x.
$$
The last error is at most $1/(2n)$ because $c$ exceeds every fixed power of $H$. Thus a single coefficient $1+c^2$ handles both the rational and real parts. Both choices of $s$ work. Rounding the resulting generators back to the cyclic group costs at most another $1/(2n)$.

## Closing the argument

The support of $P$ lies within $1/n$ of short signed sums of boundedly many generators. Pigeonholing their phases in the central interval gives a Bohr set on which $w\ge1/4$. Consequently $n\le16 A(L)\sum_x w(x)^2$ for a polynomial $A$ of degree depending only on the number of colours. Averaging the detected translation distances gives the opposite bound
$$
\delta^2\sum_x w(x)^2\le8n\exp(-\delta^2L/16)
$$
for a constant $\delta>0$ depending only on the number of colours. Choosing $L$ sufficiently large forces a contradiction.
