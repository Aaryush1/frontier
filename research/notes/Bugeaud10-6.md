# An explicit sequence for Bugeaud 10.6

Enumerate the following set of positive integers in increasing order, discarding repetitions.

$$S=\{2^a b:a\ge0,\ b\ge 1,\ b=1\text{ or } a\ge 1+\exp(b)\}.$$

Here both parameters are integers. This gives the ratio bound with constant **one** and a dense orbit for every irrational multiplier. The existence result also follows from M. Boshernitzan, *Homogeneously distributed sequences and Poincaré sequences of integers of sublacunary growth* (1983), Theorem 1.5, as explained in the [revised Formal Conjectures discussion](https://github.com/google-deepmind/formal-conjectures/blob/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean). The following direct construction avoids a selection theorem.

## Gaps

Index from zero. The $n$th term is at most $2^n$, since all powers of two occur. For large $n$ the exponents of consecutive terms $u=2^a b$ and $v=2^c d$ are both at most $n+1$. Thus $b,d\le\log n$. The positive difference $v-u$ is divisible by $2^{\min(a,c)}$, and $u\le 2^{\min(a,c)}\log n$. Consequently $v/u\ge 1+1/\log n$.

## Density

Fix an irrational $\xi$, an arbitrary point on the circle and tolerance $\varepsilon>0$. Choose $N\ge1$ with $1/(N+1)<\varepsilon$ and put $F=N!$. Choose $A$ large enough that **every** multiplier up to $4NF$ is allowed at every exponent $a\ge A$.

Some $a\ge A$ satisfies $\|F2^a\xi\|>1/4$, where the norm is distance to the nearest integer. Indeed, start with the nonzero distance at exponent $A$ and double it until it first exceeds $1/4$. It then still lies at most $1/2$.

Apply Dirichlet approximation to $2^a\xi$. There is a $q$ between 1 and $N$ and an integer $z$ such that $\delta=q2^a\xi-z$ satisfies

$$\frac1{4F}<|\delta|\le\frac1{N+1}.$$

For the lower bound, multiply by the integer $F/q$ and use the choice of $a$. Taking steps of signed length $\delta$ in the appropriate direction reaches within $|\delta|$ of the chosen point in some positive number $t\le4F$ of steps. These steps land at $2^a qt\xi$ modulo one. Since $qt\le4NF$, this is a term of the orbit.

[Lean proof](../attempts/bugeaud06.problem-10-6-variant-1/20261219-aaryush1-f41b4f/solution.lean) · [Frontier result](../checks/f41b4f.json)
