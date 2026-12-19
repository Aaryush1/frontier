# A weighted greedy argument for Erdős 790

This one proof supplies both the near-linear lower bound and the
negative answer to part (iii). We drew inspiration from the dyadic
distance approach in earlier formal work by [caa1982](https://github.com/lefttosolve2/open-math-agents/pull/4146)
and [ppleskov](https://github.com/lefttosolve2/open-math-agents/pull/12946).
We consulted theorem names, overview comments and PR descriptions.
Here a deterministic choice replaces probabilistic selection and allows
arbitrary nonnegative integral weights.

## Weighted extraction

Suppose $A$ consists of at most $2^L$ positive integers. For every
assignment of weights $w:A\to\mathbb N$, there is a subset $B$ in
which no member equals the sum of two or more distinct other members and
$$ \sum_{x\in A} w(x) \le 4(L+1)(L+2) \sum_{x\in B} w(x). $$

Recursively split $A$ at a median, recording the pivot on the lists of
all participating elements. Each element records at most $L$ pivots.
Every two different elements have a common pivot between them. Add zero
to every list.

For $x>0$ put $c(x)=\lfloor\log_2 x\rfloor$, and set $c(0)=0$.
For each pivot $p$ recorded by $x$, let $i=c(|x-p|)$ and forbid all
nonnegative indices from $i-L$ through $i+1$ that lie strictly below
$c(x)$. Each set $F(x)$ of forbidden indices has size at most
$K=(L+1)(L+2)$.

Process the magnitude classes in increasing order. Color each class with
one of $2K$ colors. A member $x$ survives if its class receives a color
absent from its forbidden list. Every member has at least half the colors
available since all its forbidden indices have already been processed.
Averaging by weight gives a choice retaining at least half of the
current class's weight. Finally take the heaviest color among survivors.

## Why this works

Suppose $x$ is a sum of distinct other members of this color, with
largest terms $y>z$. Then
$$2z\le x,\quad z\le x-y\le 2^Lz,\quad x\le 2^Ly.$$

* If $c(y)=c(z)$, the pivot zero puts $c(z)$ on the forbidden list of $x$.
* Otherwise take a common pivot $p$ between $x$ and $y$. The larger
  distance to it is between $(x-y)/2$ and $x-y$. The corresponding
  endpoint forbids $c(z)$ since $c(z)$ is strictly below both endpoint
  classes.

Either way two selected members conflict.

For arbitrary $n$ integers, discard zero and work on the larger of the
two sign classes, reflecting negatives. The checked inequality for
$n\le 2^L$ is
$$n-1\le 8(L+1)(L+2)\,l(n).$$
Since squared logarithms grow more slowly than every positive power,
$l(n)\ge n^{1-\varepsilon}$ eventually for each $\varepsilon>0$.
The exact order-of-growth question in part (i) remains separate.
