# A179524 and the two split cases

For an odd prime $p=2m+1$, work modulo $p^2$ and write $s=-p/2$.
In the first case $p=x^2+5y^2$. The target value is $4x^2-2p$.
In the second case $2p=x^2+5y^2$. The target is $2x^2-2p$.
The first checked file contains the full reduction in the namespace
`SunH`, including the finite differential equations, reflection step and
evaluation after extending the coefficient ring. See [the earlier account of the inert case](A179524-3.md)
for the common polynomial reduction, and the
[prior split-case formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000032).

Let $C_j=\binom{2j}j$ and $X_m=(-4)^m C_m^2$. Reversing the outer
sum and using the finite Clausen identity expresses the sum at the
required argument as $A(t)=X_m y(t)^2$, where $y(0)=1$ and $A$
is symmetric under $t\mapsto 1-t$. We need an identity suited to
the fourth-degree polynomial whose reciprocal square root has the
desired coefficients.
For either root $r^2=5$, put $B=2+r$, $t=B/4$ and $t'=1-t=(2-r)/4$. Then $16tt'=-1$. Write
$$
G_m(t)=[v^{2m}]\frac1{\sqrt{1+4v^2+4t v^4}}
       =\sum_{k=0}^{\lfloor m/2\rfloor}(-1)^{m-k}C_{m-k}\binom{m-k}k t^k,
\qquad Q(t)=(-4)^m G_m(t)^2.
$$
Work in the quadratic ring modulo $p^2$. The reduction gives
$$
\boxed{2A(t)=(1+(1-t)^p-t^p)Q(t)+2t^p Q(1-t).}
$$
Here $A(t)=\sum_j q_j(t(1-t))^j=X_m y(t)^2$ from inert/PLAN.md. This formula is an identity of polynomials modulo $p^2$, so only coefficient comparisons at zero are needed.

## Proof of the bridge

The normalized polynomial $g(t)=G_m(t)/((-1)^m C_m)$ is the terminating hypergeometric series
$$
g={}_2F_1(1/4+s/2,3/4+s/2;1+s;t).
$$
In fact the consecutive coefficient ratio is $(4k+1+2s)(4k+3+2s)/(16(k+1)(k+1+s))$ until the series terminates. The series $y$ has the same ratio with $4s$ instead of $2s$ in both numerator factors. The two polynomials coincide modulo $p$.

Directly modulo $t^p$ the transformation is
$$
y(t)=\frac{3+(1-t)^p}{4}g(t).
$$
To verify it, write $D=t(1-t)$, $l=1-2t$, $a=1/4+s/2$, $b=3/4+s/2$, $c=1+s$, $\delta=s/2$. The equation of $g$ is
$$
Dg''+(c-(1+c)t)g'-abg=0.
$$
For $u=(3+(1-t)^p)/4$ one has $(1-t)u'=\delta u$ modulo $t^p$ since $-p/4=\delta$ and $p(1-t)^p=p(1-t^p)$ modulo $p^2$, which suffices because the ODE only requires coefficients through degree $p-2$. Thus
$$
D(ug)''+c l(ug)'-(a+\delta)(b+\delta)ug=0\pmod{t^{p-1}}.
$$
This follows by substituting $u'=\delta u/(1-t)$ and $u''=\delta u/(1-t)^2$, using $\delta^2=s\delta=0$. Matching coefficients through degree $p-1$ gives the stated transformation. In particular
$$
2A(t)=(1+(1-t)^p) Q(t)\pmod{t^p},
$$
as $((1-t)^p-1)^2=0$ modulo $t^p$ and $p^2$.

For a cleaner differentiation step replace $u$ by $u_0=(3+(1-t)^p+t^p)/4$. This differs only by a multiple of $t^p$. The derivative identity then differs by a multiple of $t^{p-1}$, and the ODE by a multiple of $t^{p-1}$.

Since $A(t)=A(1-t)$ and $Q\equiv A\pmod p$, the polynomial
$$
B(t)=(1+(1-t)^p-t^p)Q(t)+2t^p Q(1-t)
$$
is symmetric. Indeed $B(t)-B(1-t)=(1-t^p-(1-t)^p)(Q(t)-Q(1-t))=0$ modulo $p^2$. Now $2A-B$ is divisible by $t^p$ and by $(1-t)^p$, and has degree strictly below $2p$. This proves the boxed identity.

## Required local CM inputs

Write $T=4x^2-2p$ for $p=x^2+5y^2$, or $T=2x^2-2p$ for $2p=x^2+5y^2$.
Take $w=(1-t)^p$, $z=t^p$. In the first case let $w_0=1-t$, and in the second let $w_0=t$. The required inputs are
$$
Q(t)\equiv T\pmod p,\qquad 2w Q(t)=T(w_0+w)\pmod{p^2}.
$$
At $1-t$ these give $2z Q(1-t)=T(1-w_0+z)$. Thus the right side of the boxed identity is
$$
2wQ(t)+2zQ(1-t)+(1-w-z)Q(t)=T(1+w+z)+T(1-w-z)=2T.
$$
