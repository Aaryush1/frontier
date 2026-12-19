# Restrictions on the jumps of A260194

We study whether every positive integer occurs as a jump. This remains open. The three Lean files are standalone developments using the same namespace. Compile each separately. The large finite computations are external to Lean.

## Three consecutive jumps are pairwise coprime

Write $D_n=a(n+1)-a(n)$, with the first term at index zero. The first two jumps are zero. For $n\ge 2$, $D_n=\gcd(a(n),a(n-2))$, so all later jumps are positive. Since $a(n)-a(n-2)=D_{n-2}+D_{n-1}$, we have
$$
D_n=\gcd(a(n),D_{n-2}+D_{n-1}).
$$

The pair $D_2,D_3$ is $1,1$. If two successive jumps $x,y$ are coprime, their sum is coprime to both. The next jump divides that sum, so it too is coprime to both. Induction gives pairwise coprimality for every triple starting at index 2 or later.

The accompanying Lean file proves this in `adjacent` and `two_apart`, where `jump i` denotes $D_{i+2}$. It also proves that every positive jump through 13 occurs at an index at most 3063. The computation tracks a bit mask with bit $d$ set when a jump of size $d$ has occurred. After 3062 steps starting at index 2 the mask is $16382=2^{14}-2$.

### Finite search

For a separate computation, initialize $(x,y,c)=(1,1,3)$ at $n=4$, representing $(D_{n-2},D_{n-1},a(n))$. For each index through $10^9$ inclusive, compute $d=\gcd(x+y,c)$, record the first occurrence of $d$, then update the state to $(y,d,c+d)$. Include $D_2=D_3=1$. A second computation uses the original three terms and takes the gcd of the outer two directly.

The positive jump sizes found are 1 through 13, 16 through 25, and 29, 31, 32, 41, 43, 44, 64. The first jump of 64 occurs at index 694917755 with $a(n)=1600437952$ and preceding jumps 23 and 41. No jump of 14 or 15 occurs within this range. The billion-step search is computational evidence only.

### A finite test for boundedness

If all positive jumps are at most $B$, let $L=\operatorname{lcm}(1,\ldots,2B)$. Then $(x,y,c\bmod L)$ determines the next jump because $x+y$ divides $L$. The reduced state is finite, hence the jumps would eventually repeat. Conversely, any eventual period bounds the jumps.

One can therefore seek a certificate of failure by finding two equal pairs of preceding jumps whose current terms differ by a multiple of every pair sum encountered between them. Replaying that segment adds the same offset to every term, leaving each gcd unchanged, so the segment repeats forever. No such certificate is claimed here. Neither the finite search nor the coprimality restriction settles whether every positive jump occurs.

## Any eventual period must already work from jump 26

Let $D_n=a(n+1)-a(n)$ using Frontier's zero-based indexing. The following is a partial result about A260194.

**Theorem.** If $P>0$ and $D_{i+P}=D_i$ for all sufficiently large $i$, then this equality holds for every $i\ge26$.

The accompanying Lean proof is `JumpStudy.transfer`. Its `jump i` means $D_{i+2}$, so the conclusion starts at offset 24. The numerical bounds below are separate computations.

### Why the start of a period can be moved back

For $n\ge4$, put $(x,y,c)=(D_{n-2},D_{n-1},a(n))$. The recurrence gives
$$
d=D_n=\gcd(c,x+y),\qquad (x,y,c)\longmapsto(y,d,c+d).
$$
In particular every positive jump divides both its starting and ending terms. Successive jumps from $D_2=D_3=1$ are coprime by induction since $d$ divides $x+y$.

Eventual periodicity makes all jumps bounded, say by $B$. Choose an arbitrarily large multiple $L$ of $(2B)!$. The increasing sequence must hit $L$. Indeed, at a term below $L$ the next positive jump divides both that term and $L$, so it is at most the remaining distance.

At $c=L$, let the three preceding jumps be $w,x,y$. Since $x$ divides $L-y$ and $L$, it divides $y$, hence $x=1$. Also $w$ divides $L-y-1$ and $L$, so $w$ divides $y+1$. Conversely $y$ divides $w+1$. Thus $y-1\le w\le y+1$. If $y>3$, then $w+1$ is a multiple of $y$ strictly below $2y$, forcing $w=y-1$. This would imply $w\mid 2$ despite $w>2$. Hence $1\le y\le3$.

Subtract $L$ from the term coordinate. This preserves all subsequent transitions because every actual pair sum divides $L$. Starting at $(1,y,0)$, direct iteration reaches $(2,1,57)$ in 20, 25, or 20 steps respectively for $y=1,2,3$. The same state occurs at $n=28$ in the original sequence. The two incoming jumps at this state are $D_{26},D_{27}$. Consequently the entire jump sequence starting at index 26 occurs again arbitrarily late. Taking a copy inside the periodic tail proves the theorem.

### A restriction on the sum over one period

Let $C$ be the sum of one period, so $a(n+P)=a(n)+C$ for $n\ge26$. At any $n\ge28$, set $s=D_{n-2}+D_{n-1}$ and $d=D_n$. For every integer $k\ge0$,
$$
\gcd(a(n)+kC,s)=d.
$$
In particular $d\mid C$. For each prime $q\mid s/d$, if $q$ did not divide $C/d$, some nonnegative $k$ would make $a(n)/d+kC/d$ zero modulo $q$, contradicting the equality. Therefore
$$
d\,\operatorname{rad}(s/d)\mid C,
$$
where the radical is the product of distinct prime factors, with empty product 1.

### Finite computation

Start at $(2,1,57)$ and iterate the displayed transition for $28\le n\le10^9$, recording each distinct $(s,d)$. The least common multiple of the required divisors is **12,389,728,569,235,617,600**. For example, at $n=104712801$ the sum is 73 but the jump is 1, so the constraint still contributes 73. The last term computed is $a(1000000001)=2303060916$. Since $a(26)=54$, a period $P\le999999975$ would give $C=a(26+P)-54$ smaller than the required divisor. Thus every eventual period exceeds that bound.

The calculation can be reproduced with the following Python code. The separate C++ implementation records the distinct pairs for faster checking.

```python
from math import gcd, lcm
x, y, c = 2, 1, 57
pairs = set()
for n in range(28, 10**9 + 1):
    s = x + y
    d = gcd(c, s)
    pairs.add((s, d))
    x, y, c = y, d, c + d

def radical(m):
    r = 1
    for q in range(2, m + 1):
        if m % q == 0:
            r *= q
            while m % q == 0:
                m //= q
    return r

assert c == 2303060916
assert lcm(*(d * radical(s // d) for s, d in pairs)) == 12389728569235617600
```

A bounded sequence of jumps is eventually periodic because the pair of preceding jumps and the current term modulo $(2B)!$ form a finite deterministic state. The bound above excludes short cycles. It does not exclude longer ones, and even unboundedness would not by itself establish that all positive integers occur.

## A jump of at least 73 must occur

Use the zero-based indexing in the pinned statement and write $D_n=a(n+1)-a(n)$. There exists an $n$ with
$$
a(n)\le 326194526925273280539989974769664,\qquad D_n\ge73.
$$
This is a lower bound for the maximum jump. It leaves open whether 73 occurs exactly, whether the jumps are unbounded, and whether every positive integer occurs.

### The finite input

At $n=104712801$ the three terms ending at $n$ are
$$
241159991,\quad 241160032,\quad 241160064.
$$
Thus the last two jumps have sum $41+32=73$. This is a finite calculation outside Lean. The following Python code reproduces it directly from the recurrence.

```python
from math import gcd
x = y = z = 1
for i in range(2, 104712801):
    x, y, z = y, z, z + gcd(z, x)
assert (x, y, z) == (241159991, 241160032, 241160064)
```

The accompanying Lean theorem `JumpStudy.force` proves the implication from the term value and pair sum. Its `jump i` is $D_{i+2}$, so take $t=104712801-28$. The proof reuses the coprimality and common-multiple arguments of the preceding sections, now with a finite cutoff.

### The translation

Let $C=241160064$ and $L=58\operatorname{lcm}(1,\ldots,72)=326194526925273280539989733609600$. The choice of 58 gives $73\mid C+L$. Suppose all jumps starting at terms at most $C+L$ are at most 72.

At index $n\ge4$ record the state $(x,y,c)=(D_{n-2},D_{n-1},a(n))$. The next jump is
$$
d=\gcd(c,x+y),
$$
since $a(n-2)=c-x-y$. The next state is $(y,d,c+d)$. The jumps are positive from index 2 onward, and each divides both its starting and ending terms. Adjacent positive jumps are coprime by induction from $D_2=D_3=1$, since each new jump divides the sum of its two predecessors.

The sequence must hit $L$ exactly. At any starting term $c<L$ from index 2 onward, the positive jump divides both $c$ and $L$ and therefore cannot exceed $L-c$. At $L$ call the three preceding jumps $w,x,y$. Then $x$ divides $L-y$ and $L$, so coprimality forces $x=1$. Also $w\mid y+1$ and $y\mid w+1$. If $y>3$, these divisibilities force $w=y-1$ and then $w\mid2$, impossible.

From each state $(1,y,L)$ with $y=1,2,3$, direct iteration gives $(2,1,57+L)$ after 20, 25, 20 steps respectively. Lean checks all three cases. The original state at index 28 is $(2,1,57)$.

Now compare the runs starting from these two states. As long as the original term $c$ is at most $C$, if the incoming pair agrees, the two jumps
$$
u=\gcd(c,x+y),\qquad v=\gcd(c+L,x+y)
$$
both divide $L$ by the assumed bound. Hence $u\mid v$ and $v\mid u$. The jumps agree and the term difference stays $L$. This step needs no divisibility assumption on the pair sum.

Consequently the translated run reaches $(41,32,C+L)$. Its next jump is $\gcd(C+L,73)=73$, contradicting the assumption. If the assumption already fails earlier, that earlier jump itself gives the claimed bound.


## The least period sum under boundedness

**Theorem.** If the jumps are bounded, let M be the least common multiple of all positive jumps. The smallest eventual period has sum **exactly M**, and it already works from jump 26. For every n ≥ 28, with s = D(n−2)+D(n−1) and d = D(n), one has

    d · rad(s/d) divides M.

Consequently every prime divisor of an observed pair sum divides some actual jump. More precisely, if a prime p divides s/d, some jump is divisible by p^(1+v_p(d)). This converts the previous constraint on a hypothetical period sum into a constraint on the jump set itself.

### Proof

Use the state (x,y,c) = (D(n−2),D(n−1),a(n)). It advances to (y,d,c+d), where d=gcd(c,x+y). Each jump starting from index 2 is positive and divides its two endpoint terms. Adjacent positive jumps are coprime by induction from 1,1.

The value M is reached exactly since each step before M divides the positive distance remaining. The finite checks show 1 through 13 all occur after index 27 and every earlier positive jump also occurs there. In particular M exceeds 57 and is divisible by every positive integer up to 14. At M the three prior jumps w,x,y satisfy x | y since x divides M and M−y. So x=1. Then w | y+1, y | w+1. For y≥4 this forces w=y−1 and w | 2, impossible. From (1,y,M), for y=1,2,3, the first 20,25,20 steps respectively give (2,1,M+57). Indeed each of those pair sums is at most 14 and divides M, as checked below. The state (2,1,57) is at index 28.

Compare the two runs. Given identical incoming pairs at c and c+M, both gcd outputs divide M, being actual jumps. Each therefore divides the other. This preserves the state difference forever. Thus a period P beginning at index 26 has sum M.

Conversely every eventual period sum C is divisible by each jump in its periodic tail, since a jump divides its starting term and the term one period later. The periodicity just proved from index 26 and the small checks ensure that all positive jumps occur arbitrarily late. Thus M divides C. Any shorter eventual period would have smaller sum by positivity, a contradiction.

At any state from index 28 we have gcd(c+kM,s)=d for all k≥0. If p divides s/d and p does not divide M/d, choose k making (c+kM)/d zero modulo p. This contradicts the gcd equality. Multiplication over distinct p proves the claim, and the prime-power conclusion follows from the definition of LCM.

### Consequences and next test

The previous computation at n=104712801 has s=73,d=1. If bounded, at least one jump is a positive multiple of 73. Thus either 73 itself occurs or the jumps attain at least 146, including the unbounded case. This improves the earlier alternative of 73 or a strictly larger jump. It does not prove that 73 occurs.

For any proposed bound B≥13 set L=lcm(1,...,B). Boundedness by B holds if and only if these finite checks succeed.

1. All jumps up to term L+57 are ≤B, and the state (2,1,L+57) occurs.
2. For the transitions from (2,1,57) up to but excluding (2,1,L+57), each d·rad(s/d) divides L.

Necessity follows because M divides L and the period of sum M can be repeated L/M times. Sufficiency follows from gcd(c+kL,s)=d for all k≥0 under the divisibility condition, allowing the segment to repeat indefinitely. Check 1 can stop immediately if the value L+57 is exceeded without a match. This is a finite criterion, potentially very expensive.

A sharper next search is for other small missing primes among observed pair sums. Each such prime p gives the alternative that either p occurs exactly or the maximum is at least 2p. Further work is needed to force individual composite jumps or establish unboundedness.

In fact, either 73 occurs infinitely often or jumps of at least 146 occur infinitely often. In the bounded case the positive multiple of 73 recurs on the periodic tail. In the unbounded case removing a finite prefix leaves the sequence unbounded.

The small constants can be checked with Python 3.9 or later.

```python
"""Check the small constants used in the A260194 LCM theorem."""
import math

def step(x, y, c):
    d = math.gcd(c, x+y)
    return y, d, c+d

x, y, c = 1, 1, 3
early = {1}
for n in range(4,28):
    x, y, c = step(x,y,c)
    early.add(y)
assert (x, y, c) == (2, 1, 57)
first = {}
for n in range(28,3064):
    x, y, c = step(x,y,c)
    first.setdefault(y,n)
assert early <= first.keys()
assert all(k in first for k in range(1,14))
print("First tail occurrences", sorted(first.items()))
for seed, length in ((1,20),(2,25),(3,20)):
    x,y,c=1,seed,0
    sums=[]
    for _ in range(length):
        sums.append(x+y)
        x,y,c=step(x,y,c)
    assert (x,y,c)==(2,1,57)
    assert all(math.lcm(*range(1,14)) % s == 0 for s in sums)
    print("Incoming",seed,"steps",length,"max sum",max(sums))
```
