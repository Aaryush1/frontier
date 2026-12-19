# Erdős 18 and short representations by divisors

For a practical number $m$, write $h(m)$ for the largest, over
$1\le x\le m$, of the minimum number of distinct divisors of $m$
whose sum is $x$. The Lean theorem `five` gives the following explicit
bound for all $n\ge 48$.

$$ h(n!) \le 901\left(\lfloor \log_2 n \rfloor + 1\right)^5. $$

This implies the subpolynomial bound of (b). Since $n!$ is practical and
$\log(n!)\ge n$ for $n\ge14$, it also gives the required infinitely many
examples in (a). Both conclusions use exponent 6 as an eventual strict
upper bound.

[Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos18-harmonic-shifts/tree/4b2ed2d07693602fa3b87fb5aa72fe16933f98af)
obtained a polylogarithmic bound. Kohlmeyer and Kruer developed the
digit, lifting and radix methods. A [fifth-power refinement in Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos18.erdos_18c.lean)
uses the branching levels of a binary trie. The formalization here was
written independently using the mathematical information in the public
outline and theorem headings.

## Which bits can we change?

A finite set $D$ of digits admits a mask $I$ if there is a nonempty
$T\subseteq D$ with the following property. Given $a\in T$ and $i\in I$,
some $b\in T$ satisfies

$$ b\equiv a+2^i \pmod{2^{i+1}}. $$

The higher bits can change. For $D\subseteq[0,2^L)$, there are at least
$|D|$ admissible masks contained in the first $L$ bits. Split at the
highest bit, writing $A$ for the lower half and $B$ for the upper half
translated down. Masks for the union lift by retaining every available
representative. Masks for the intersection lift with the top bit added,
since both representatives exist. The two families are disjoint, and
the union and intersection cardinalities add up to $|D|$.

## Constructing a small sum

Put $P(u)=\prod_{p\le u}p$ over primes and $H(u)=2^uP(u)$. For
$1\le L\le u<2^r$, take zero and all divisors of $P(\lfloor L/2\rfloor)$
as digits. The primorial estimate places these digits below $2^L$.
The inequality

$$2^x\le(x+1)\,\mathrm{lcm}(1,\dots,x)\le (2^r)^{1+\pi(x)}$$

holds for $x<2^r$. The masks have at most $(L+1)^s$ possibilities
when $s$ is their maximum size, by padding an enumeration. Comparing
with the digit count gives $L\le 3r^2s$.

Adding possible sums unions their masks. Multiplying a digit by $2^v$
translates its mask by $v$. To cover $L$ consecutive positions with
enough space on both sides, every remaining position can be reached by
$s$ of at most $2L$ shifts. A greedy shift therefore covers at least
$1/(6r^2)$ of those still uncovered. Each $12r^2$ shifts at least
halve their number, so $12r^3$ shifts suffice for the band. Split an
interval in the middle, and on each side repeatedly cover the inner
half, rounding up, until no bits remain. This costs at most $24r^4$
digits in total. Correcting bits from low to high now reaches every
residue modulo $2^k$ for $k\le u$.

For $0<x<2^u$ reserve $9r+1$ high bits. On the remaining $k$ bits
the total sum is at most $24r^4 2^k$, which is below or equal to $x$
since $24r^4\le 2^{9r}$. Use the binary expansion of the remaining
multiple of $2^k$ to finish. Very small $x$ need just the binary
expansion. Merge equal summands by doubling. Every remaining term
has form $2^i d$ with $d\mid P(u)$ and $i\le u$, so the terms are
distinct divisors of $H(u)$.

## Transferring to a factorial

If a factor $B$ has all prime factors at most $A$ and $B\le A^t$, peel
off at most $t$ factors of size at most $A^2$. While $B>A$, its smallest
divisor exceeding $A$ has this size bound, by removing one prime.
For a radix $b$ represent the remainder modulo $b$ using small divisors
and multiply a representation of the quotient by $b$. Distinctness
across the two groups follows from the first group's sum being less than $b$.

For $u=16\cdot 2^i$ take $A=2^{u/2}$. The quotient $H(2u)/H(u)$
costs at most twelve radices. Start with $H(16)$ at cost 85 and
choose $3u\le n<6u$. The host divides $n!$ since $P(u)\mid u!$ and
$2^u\mid(2u)!$. The remaining factor costs at most $12r$ radices
for $r=1+\lfloor\log_2 n\rfloor$. As $i<r$ this gives a total at most
$85+24r(24r^4+9r+1)\le901r^5$.
