# A conditional route to Green 17(ii)

**Status.** The file [Green17RankOne.lean](Green17RankOne.lean) proves a reduction. The rank-one recurrence premise remains open here. This file does not establish [Green 17(ii)](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/GreensOpenProblems/17.lean#L115) and has no Frontier verdict.

## A finite matrix question

For every positive integer $k$, is there a dimension $m$ such that every subset of $G=\mathbb F_3^{m\times m}$ of density at least $1/k$ contains
$$
X,\quad X+uu^\top,\quad X+2uu^\top
$$
for some nonzero $u\in\mathbb F_3^m$? This is the proposition `RankRecurrence`. A positive answer for symmetric matrices would suffice, by taking a dense coset of the symmetric subspace.

For any particular $k,m$ for which the answer is positive, `Transfer.bound` proves that every $A\subseteq\mathbb F_3^n$ satisfies
$$
k2^n|A| \le 6^n + k3^m(3^n + R(A)),
$$
where $R(A)$ counts ordered pairs $(x,d)$ with nonzero $d\in\{0,1\}^n$ and $x,x+d,x+2d\in A$. Thus for density at least $\alpha>0$, choosing $k>3/\alpha$ and $2^n\ge k3^m$ gives $R(A)\ge 6^n/(k3^m)$. The theorem `transfer` proves the implication to the full pinned statement.

## Proof of the transfer

The idea of random coordinate probes follows the [balanced-direction sampling reduction](https://github.com/lefttosolve2/open-math-agents/pull/166616). Here the probes are linear functionals on matrices. With probability $1/4$ use the zero functional, otherwise take $X\mapsto w^\top Xw$ for uniform $w\in\mathbb F_3^m$. For every nonzero $u$, the value on $uu^\top$ in the second case is $(w^\top u)^2$, which is $1$ with probability $2/3$ and $0$ otherwise. The mixture gives a fair bit.

Choose $n$ probes independently, forming a linear map $L$, and take an independent uniform offset $t\in\mathbb F_3^n$. The expected density of the preimage of $A$ under $X\mapsto t+L(X)$ is $|A|/3^n$. For fixed $X$ and $u\ne 0$, the pair $(t+L(X),L(uu^\top))$ is uniform over all $6^n$ possible starting points and binary differences, including zero. Remove all $X$ where some such pair gives a counted progression or a zero difference. This costs expected density at most $3^m(R(A)+3^n)/6^n$. The remaining set has no rank-one progression, giving the inequality.

## Why a separate recurrence argument is needed

The map $Q(v)=vv^\top$ on a countable direct sum of copies of $\mathbb F_3$ has symmetric derivatives $Q(v+h)-Q(v)-Q(h)=vh^\top+hv^\top$. Taking disjoint nonempty coordinate blocks for $h$ gives infinitely many independent derivative maps, even after restricting $v$ to later blocks. The target has exponent three, so a finitely generated group of these maps is finite. This blocks a direct use of the finite-generation hypothesis in [Zorin-Kranich, Definitions 2.21 and 4.1 and Theorem 5.32](https://arxiv.org/abs/1206.0287). The negative results about *nice* recurrence in [Zelada](https://arxiv.org/abs/2607.27582) concern a different requirement and do not refute this premise.

## Reproduction

From Frontier’s `lean` directory, build `FormalConjectures.GreensOpenProblems.«17»` and run `lake env lean` on the linked file. The pinned toolchain is Lean 4.33.1, with Formal Conjectures revision `7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc`. The final axiom check reports only `propext`, `Classical.choice` and `Quot.sound`.
