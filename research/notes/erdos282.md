# Greedy Egyptian fractions on a progression

This concerns the Graham variant of Erdős 282. The original question with
odd denominators and an odd starting denominator is separate.

[Ilia Pauzner](https://github.com/ilpauzner/formal-conjectures/blob/9f462120f7a12b6ebd0286a53bdbde1d7b4e3781/FormalConjectures/ErdosProblems/282.lean)
found the six-step phenomenon for $1$ modulo $3$. We learned the shape
of the states from headers and comments in [Marcus Buffett’s port](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos282.erdos_282.variants.graham.lean).
Here we derive a one-step invariant and allow a common scale $D$.

For **every positive integer $D$**, use denominators congruent to $D$
modulo $3D$. For every positive $q$ in row 1 of the table, the starting value
$$ x=\frac1{D(3q-1)} $$
satisfies Graham's criterion since $\gcd(3q-1,3)=1$, but the greedy
algorithm leaves a positive remainder at every finite stage. Examples
include $D=1,q=30$, giving $1/89$, and $q=30+70j$ for any $j\ge0$.

The state $(m,q)$ represents $m/[D(3mq-1)]$. The reciprocal lies
strictly above $D(3q-2)$ and below $D(3q+1)$. Hence the next choice is
$D(3q+1)$, as long as earlier choices are smaller. Write $u=m+1$ for
$m<6$, and $u=1$ for $m=6$. Subtracting the chosen reciprocal gives
state $(u,t)$ where
$$ (m+1)t = 3m q^2+(m-1)q+2\,\mathbf 1_{m=6}. $$
The table ensures $t$ is integral and in the next row. Since $t>q$,
earlier choices are indeed always smaller.

| $m$ | parity of $q$ | $q$ mod 3 | condition at 5 | $q$ mod 7 |
|---|---|---|---|---|
|1|even|any|0 mod 5 or 11,14 mod 25|2,5|
|2|even|0|0,19 mod 25|6|
|3|even|any|0,20 mod 25|4|
|4|even|any|0,10 mod 25|3|
|5|even|0|0,1 mod 5|1|
|6|even|any|0,4 mod 5|2|

The Lean kernel checks the individual prime-power transitions using
finite residue classes of sizes at most 49. Induction on the length of
the run then proves strict positivity for all lengths.
