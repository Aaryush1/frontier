# Subcompleteness at the square-root threshold

Suppose $A\subseteq\mathbb N$ has at least $\sqrt{2N}$ elements in $[1,N]$
for every sufficiently large $N$. Write $a_0<a_1<\cdots$ for its positive
elements and $\Sigma B$ for the set of finite subset sums of $B$. Taking
$N=a_n-1$ gives
$$
2a_n\le n^2+2
$$
for every large $n$. We seek an infinite arithmetic progression in $\Sigma A$.

## Dense prefixes

First suppose $a_n/n$ does not tend to infinity. If eventually $a_n\le3n/2$,
the set of positive elements has lower density at least $2/3$, so every large
integer is a sum of two distinct terms. In the other case choose an integer $C\ge2$ such that
$a_n\le Cn$ infinitely often. We claim that for arbitrarily large such $n$,
$$
16\sum_{i<n}a_i\ge9n^2.
$$
Choose a large $m$ with $2a_m>3m$, and take the least $n\ge2m$ with
$a_n\le Cn$. If $n\le4m$, put $k=m$. Otherwise put $k=\lfloor n/2\rfloor$.
In the latter case minimality gives $a_k>Ck$. In either case $2k\le n\le4k$
and $2a_k>3k$. Since $a_i-i$ is nondecreasing, summing separately before
and after $k$ gives
$$
2\sum_{i<n}a_i\ge n^2+k(n-k)\ge9n^2/8.
$$

There is a fixed positive difference $d$ achieved infinitely often by pairs
of terms. This follows by counting consecutive gaps inside dense prefixes.
We claim that after any fixed initial deletion, there are arbitrarily large
such $n$ for which the remaining first $n$ labels give a progression of step
$d$ with span at least $n^2/2$ plus any prescribed fixed margin.

Set $Q=64C$, $R=2QdC$, $B=8CdR$. Take a fixed number of disjoint pairs
of difference $d$ beyond the deletion, choosing one member from each to
give a progression of span at least $B$. Let $m_0$ exceed all indices used
in this initial construction. Use one of the arbitrarily large $n$ above.

Among the unused labels with indices in $[m_0,n)$ choose
$p=\lfloor n/Q\rfloor$ disjoint pairs with differences multiples of $d$
between $R$ and $B$. Indeed, group available integers $z$ by
$(\lfloor z/B\rfloor,z\bmod d,z\bmod R)$. Two in the same group form a
suitable pair. At each step more than $(Cn/B+1)dR$ terms remain for
large $n$, so the pigeonhole principle applies. Toggling each pair extends
the progression by its difference. Its span is now at least $pR\ge dCn$.

Group the remaining labels by residue modulo $d$, in batches of $d$.
Each batch sums to a multiple of $d$ at most $dCn$ and can be added to
extend the progression. At most $d^2$ labels go unused. The total sum of
the labels outside these batches is at most $(m_0+2p+d^2)Cn\le3n^2/64$
for large $n$. Thus the span is at least $33n^2/64$, proving the claim.

The set $R$ of residues modulo $d$ achieved by subset sums stabilizes at
some finite prefix. For every later label $a_i$ we have $R+a_i\subseteq R$,
and hence equality. Choose a representative of each residue in the fixed
prefix, with value at most $B_0$. Apply the claim after deleting that prefix.
If the progression begins at $x$ and has span $W$, the original first $n$
labels therefore represent every integer $y$ in $[x+B_0,x+W]$ with
$(y-x)\bmod d\in R$. Choose the margin large enough that this interval
has length at least $(n^2+2)/2$. Adding $a_n$ extends its upper endpoint
by $a_n$, preserving the residue condition and overlap. Since $a_n\ge n+1$,
the same length inequality holds at the next index. Continue indefinitely.
The residue zero in $R$ gives the required progression.

## Sparse prefixes

Now suppose $a_n/n\to\infty$. Split the sequence into five disjoint
subsequences by index modulo five. Each increasing subsequence $b_i$ satisfies
$b_i/i\to\infty$ and $b_i\le C(i+1)^2$ for some constant $C$.

### Bounded gaps at every fixed step

For each integer $d>0$ the nonnegative integers $r$ for which $rd$ is a
subset sum of such a subsequence have bounded gaps. Divide the indices
into successive blocks of length $d^2$. In each block choose $d$ terms of
one common residue modulo $d$ and let $w_i$ be their sum divided by $d$.
Then $w_i/i\to\infty$ and $w_i=O((i+1)^2)$. Consequently
$w_n\le\sum_{i<n}w_i$ for all large $n$. The subset sums of a fixed
initial segment have bounded gaps up to their total. Adjoining each next
term preserves that gap bound because the interval and its translate
overlap. Their totals tend to infinity, proving the assertion.

Write $B_1,B_2,B_3$ for the sets of subset sums of the first three
subsequences. In particular each has bounded gaps by the case $d=1$.

### A finite set of frequencies

Take $m=4n+1$ and $U_j=B_j\cap[0,n]$. For constants $\gamma_j>0$,
each $|U_j|\ge\gamma_j m$ for all large $n$. For $0\le r<m$ let
$$
u_j(r)=m^{-1}\sum_{x\in U_j}e^{-2\pi i r x/m}.
$$
Parseval gives $\sum_r |u_j(r)|^2=|U_j|/m\le1$. In particular
$\sum_r|u_2(r)u_3(r)|\le1$. Write $c_r=u_1(r)u_2(r)u_3(r)$.
The zero coefficient is at least $\delta=\gamma_1\gamma_2\gamma_3$.

Take $\epsilon=\delta/4$. At most $\epsilon^{-2}$ indices $r$ have
$|u_1(r)|>\epsilon$. List their frequencies $r/m$, padding by zeros to
a fixed length, and pass to a subsequence on which all entries converge.
Let $d$ be a common positive denominator for the rational limits.

### Damping the irrational limits

Let $b_i$ be the fourth subsequence. For every irrational $\alpha$, there
is a constant $\eta>0$ such that arbitrarily far along the sequence one
can choose a finite subset with sum $s$ satisfying
$\|\alpha s\|_{\mathbb R/\mathbb Z}\ge\eta$.

Here are details. Take arbitrarily large record denominators $q$ with
$\|q\alpha\|<\|j\alpha\|$ for $1\le j<q$, using the pigeonhole principle.
For $1\le j<q$, the nearest-integer fractions at $j$ and $q$ are distinct,
as equality would force the error at $q$ to be larger. Taking the determinant
gives $1\le q\|j\alpha\|+j\|q\alpha\|<2q\|j\alpha\|$.
Any fixed tail contains at least $c\sqrt q$ labels smaller than $q$ for all
large $q$, by the quadratic bound. Their fractional parts are separated
by $1/(2q)$ on the circle. Thus their distances to the nearest integer
sum to at least a fixed positive constant. If none individually has
distance at least a small $\eta$, accumulate terms on one side of zero
until their total distance first reaches $\eta$, remaining below $2\eta<1/2$.

For each irrational limit choose sufficiently many such subset sums on
disjoint blocks so that the product of their factors
$(1+e^{-2\pi i\alpha s})/2$ has absolute value less than $\epsilon/3$.
Use disjoint blocks also across limits, giving a single finite list $w$
of shifts. Every sublist sum belongs to the subset sums of the fourth
subsequence. Let
$$
P(\theta)=\prod_{s\in w}(1+e^{-2\pi i\theta s})/2.
$$
For the rational limits the phase at $kd$ is one. Hence, for any fixed
$H$, by continuity along the chosen subsequence we may take $n$ so large that
$\sum w+Hd\le n$ and at all listed frequencies $\theta$
$$
|P(\theta)(e^{-2\pi i\theta kd}-1)|\le\epsilon\quad(0\le k\le H).
$$

### Producing the progression

The function
$$
g(t)=\sum_{r=0}^{m-1} c_r P(r/m)e^{2\pi i rt/m}
$$
is the normalized triple convolution of the indicators of the $U_j$,
averaged over all sublist shifts of $w$. This follows directly by
orthogonality. It is nonnegative, supported on ordinary sums of the three
factors and these shifts, and has mean $c_0\ge\delta$. Take a point of
at least this mean. Changing the argument by $kd$ changes each summand by at most
$2\epsilon |u_2(r)u_3(r)|$. For the listed frequencies use the bound on
$P$ above, and for all others use $|u_1(r)|\le\epsilon$. The full change
is at most $2\epsilon<\delta$. Therefore every point in the progression
through $H$ steps has positive value. The initial point in $[0,m)$ is at
most $3n+\sum w$ by the support bound, so there is no wraparound because
$3n+\sum w+Hd<m$.
This gives progressions of step $d$ of arbitrary length in the subset sums
of the first four subsequences.

Apply the bounded gap assertion to the fifth subsequence at this same $d$.
Taking an initial progression longer than the gap bound, translates by
these subset sums cover a full infinite progression, as required.
