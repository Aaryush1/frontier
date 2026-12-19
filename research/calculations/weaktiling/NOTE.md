# Weak Tiling 4.2

Kolountzakis, Lev and Matolcsi asked whether a finite union of at least three intervals that weakly tiles its complement must tile it properly. [Pietro Bogani and OpenAI Codex GPT-6.2 Astra](https://github.com/pietrobogani/solved-conjectures/tree/f96d7c6719f856284ad7bd7c1bd72df1f64bcf31/results/weak-tiling-4-2) published a counterexample with 60 intervals. Their account credits Kenta Kitamura for related measure arguments. Our independent Lean implementation uses Bogani and Codex's mask and fractional weights, together with a finite obstruction based on forbidden distances.

## Fractional covering

Let $W$ consist of the integers $2j$ for $0\le j<900$ satisfying $j\bmod 4<2$, $j\bmod 9<3$, and $5\mid j$, together with the integers $2j+1$ in the same index range satisfying $6\mid j$ and $j\bmod 25<5$. Set $\Omega=\bigcup_{w\in W}(2w,2w+1)$.

Write $c$ for a periodic function of period 1800. On odd inputs put $c=0$. For $c(2j)$ use this table, with zero for omitted divisors.

| $\gcd(j,900)$ | 1 | 2 | 3 | 4 | 9 | 15 | 30 | 60 | 75 | 90 | 900 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $c(2j)$ | 10 | 10 | 8 | 10 | 8 | 12 | 45 | 45 | 12 | 60 | 240 |

The kernel checks $\sum_{w\in W}c(r-w)=240$ for all 1800 rows. Put mass $c(\lfloor t/2\rfloor)/240$ at every nonzero integer $t$. The omitted mass at zero is one. At each nonintegral point the row sum gives the weak tiling equation for the complement.

## Obstruction to a proper covering

Suppose there were a proper covering. Adding a unit mass at zero gives a covering of multiplicity one almost everywhere. Choose $x$ where this holds simultaneously at all $x+2z$ for integer $z$. The mass $f(z)$ in $(x+2z-1,x+2z)$ is either zero or one, with
$$\sum_{w\in W} f(z-w)=1.$$

If $f(j)=f(j+d)=1$, then $d$ cannot be a positive difference between sites of $W$. This rule starts a list of forbidden distances. Further distances can be forbidden by exhibiting a row $r$ such that for every $w\in W$ one of $|r-w|$ and $|r-w-d|$ was already forbidden. The row equation would require an occupied site $j+r-w$, yielding a contradiction. The certificate checks 724 initial differences and 119, 21, and 9 further distances in successive rounds.

For an occupied $j$, row $j+1801$ leaves only $w=1$ possible, while row $j-47$ leaves only $w=1753$. Therefore $f$ has period 1800. Let $q$ repeat the nine values
$17,5,26,26,23,26,8,14,26$. For every residue $r$, $\sum_{w\in W}q(r+w)$ is divisible by 27. Multiplying the row equations by $q$ and summing over one period now gives
$$34200=\sum_{r=0}^{1799}q(r)=\sum_{r=0}^{1799} f(r)\sum_{w\in W}q(r+w),$$
whose sides differ modulo 27. This excludes all proper tilings, including those with arbitrary real translation parameters.

The unchanged local Frontier checker returned `verified` for the negation of `WeakTiling.problem_4_2`, using Lean 4.33.1 and only `Classical.choice`, `Quot.sound` and `propext`. The optional script `mkdata.py` regenerates the tables with Python's standard library. The submitted proof checks all table entries internally.
