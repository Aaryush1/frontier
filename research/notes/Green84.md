# Ultraflat cyclic sets by a quadratic field tower

For $p=2^m$ with $m>0$, let $q=p^3-1$. There is a set $A$ of $p$ residues modulo $q$ with
$$
\left|\sum_{a\in A} e^{2\pi i ar/q}\right|\le 2\sqrt{p}
\qquad (r\ne0\pmod q).
$$
Since $p=(q+1)^{1/3}$, this gives Green 84’s **ultraflat_mod** variant. It leaves the separate Littlewood polynomial question open.

The estimate is a case of N. M. Katz, *An estimate for character sums*, J. Amer. Math. Soc. 2 (1989), 197–200. [@cybergenesis621 previously formalized this construction](https://github.com/lefttosolve2/open-math-agents/pull/5158) using polynomial Euler products and Stepanov’s method. Our independent proof uses a tower of quadratic extensions and a second moment on translates of a plane.

## Counting quadratics

Choose $\theta\in\mathbb F_{p^3}\setminus\mathbb F_p$. Label the nonzero elements of $\mathbb F_{p^3}$ by their exponents in a cyclic generator and take $A$ to consist of the labels of $\theta+x$ for $x\in\mathbb F_p$. A nonzero frequency corresponds to a nontrivial multiplicative character $f$, extended by zero at zero.

For $Q=p^{2^j}$, set $f_Q(z)=f(z^{(Q^3-1)/(p^3-1)})$. The element $\theta$ still has degree three over $\mathbb F_Q$, and $f_Q$ is a nontrivial character on $\mathbb F_{Q^3}^\times$. Write
$$
S(Q)=\sum_{x\in\mathbb F_Q} f_Q(\theta+x),\qquad
T(Q)=\sum_{a,b\in\mathbb F_Q} f_Q(\theta^2+a\theta+b).
$$

The key identity is
$$
S(Q^2)+S(Q)^2=2T(Q).
$$
The first sum uses each $y\in\mathbb F_{Q^2}$ once. The relative norm sends $\theta+y$ to $(\theta+y)(\theta+y^Q)$ since $y^{Q^3}=y^Q$. The second sum uses every ordered pair $(x,y)$ in $\mathbb F_Q^2$. Each monic quadratic arises at most twice from these two sources together. A pair of distinct roots is fixed pointwise or swapped by Frobenius. A repeated root contributes at most once from each source. There are $2Q^2$ inputs and $Q^2$ possible monic quadratics, so each occurs exactly twice.

## The plane estimate

Put $H=\mathbb F_Q\theta+\mathbb F_Q$ and $F(z)=\sum_{h\in H}f_Q(z+h)$. The correlation of two translates of a multiplicative character is $Q^3-1$ for equal translates and $-1$ otherwise, by a fractional linear change of variable. Expanding the square gives
$$
\sum_{z\in\mathbb F_{Q^3}} |F(z)|^2=Q^2(Q^3-Q^2).
$$
Each of the $Q^3-Q^2$ choices $z$ outside $H$ has $z=c\theta^2+h$ with $c\in\mathbb F_Q^\times$ and $h\in H$. Then $|F(z)|=|T(Q)|$, whence $|T(Q)|\le Q$.

It follows that $u(Q)=|S(Q)|/\sqrt Q$ obeys $u(Q^2)\ge u(Q)^2-2$. If $u(p)>2$, iteration makes $u(Q)$ unbounded. All that remains is a bound depending on the initial field.

## A nonuniform estimate on the tower

Fix $d=p^3-1$ and write $(Q^3-1)/d=A+BQ+DQ^2$ in base $Q$. On $z\in\theta+\mathbb F_Q$ the norm is
$$
P(z)=z^A(z+a)^B(z+b)^D,
\qquad a=\theta^Q-\theta,\quad b=\theta^{Q^2}-\theta.
$$
All three factors are nonzero, as are $a,b$. We bound the size of each fibre $P(z)=t$ from above by $Q/d+O_d(\sqrt Q)$.

Use a linear combination of $Z^i(Z^Q)^jP(Z)^k$ for $0\le i<L$, $0\le j<J$, $0\le k<d$. These polynomials have distinct lowest degrees if $d(L+1)<Q$. Indeed, for that degree $w=i+Qj+Ak$, we have
$$
d(w+1)\equiv d(i+1)-k\pmod Q
$$
since $dA+1\equiv0\pmod Q$. The right side lies between $1$ and $Q-1$ and determines $i,k$, after which $w$ determines $j$.

Let $R(Z)=Z(Z+a)(Z+b)$. Multiply the Hasse derivative of order $r<M<Q$ by $R^r$. On a given fibre, the resulting value for each basis polynomial agrees with a polynomial of degree less than $L+J+3M$. This follows from the Hasse product rule. Derivatives of $Z^Q$ of positive order less than $Q$ vanish, $z^Q=z+a$, and each differentiated linear factor of $P$ can be restored using a factor of $R$, leaving $P(z)^k=t^k$.

If $M(L+J+3M)<LJd$, there is a nonzero combination making these polynomials identically zero for all $r<M$. Each point of the fibre is then a root of multiplicity at least $M$, while the degree is at most $L+(J+3d)Q$. Taking
$$
v=\lfloor\sqrt Q/(16d)\rfloor,\quad
L=(3d+4)v^2,\quad J=v+1,\quad M=dv
$$
gives the stated fibre bound for all sufficiently large $Q$.

Finally, the original character sums to zero over the $d$ nonzero elements of its field. Subtract the same upper bound from all $d$ fibre sizes. The absolute values of the resulting coefficients sum to $O_d(\sqrt Q)$ because the fibre sizes sum to $Q$. Thus $u(Q)$ stays bounded, forcing $u(p)\le2$ as claimed.
