# Counts for the difference of ternary and binary digit sums

The conjecture of Charles R. Greathouse IV asks whether the difference takes every integer value infinitely often. [Mira Leung proved this](https://github.com/google-deepmind/formal-conjectures/pull/9350) using carry-free addition, second moments, a discrete sweep and a finite starting interval. We use the first two ingredients and a different finite starting interval. We choose the power of three directly from the target, then count the shifts that work.

## Bound

The Lean theorem `OpenProblemsAttempt.count` shows that for every integer $k\ge 2^{28}$ and every integer $z$ with $|z|\le\lfloor\sqrt{k}\rfloor$,

$$
4\cdot \#\{0\le n<4^k : s_3(n)-s_2(n)=z\}
\;\ge\; 3^{k-2700(\lfloor\sqrt{k}\rfloor+1)}.
$$

Here $s_b$ denotes the sum of digits in base $b$. This gives an exponent tending to $\log_4 3$ from below. We make no claim of priority or optimality for the quantitative bound. Frontier [verified the requested infinitude theorem](../../checks/554c20.json). That theorem uses the counting argument directly.

## Argument

Let $W(s)$ mean that every integer in $[-s,s]$ is attained below $2^{16s}$. The numbers $0,2,3$ give $W(1)$. Four shifts $2^p3^q$ of digit-sum difference $-4s,-2s,2s,4s$ quadruple this window. After six such steps we have $W(4096)$. Lean evaluates all 24 shifts by recursively splitting the digit blocks. Run `python3 verify.py` for an independent arithmetic check against the stored Lean source.

Given $W(s)$ for $s\ge4096$, put $r=16s$. For any $4r\le m\le s^2/64$ consider $2^m$ shifts $2^r3^q i$, $0\le i<2^m$. Write $d,t$ for one more than the integer base-three logs of $2^r,2^m$, respectively. For $|z|\le9s$ set

$$w=2d+2t-m-2z,\qquad q=\lfloor\log_3 2^w\rfloor.$$

The elementary width bounds give $r+2\le w\le m$ and $2^r\le3^q\le2^w$. Split $2^r i$ at the first $d$ ternary digits and $3^q i$ at the first $w$ binary digits. The four block lengths are $d,t,w,m$. Their signed means add up to $z$.

For a block of length $e$ in base $b$, center twice its digit sum by subtracting $(b-1)e$. The average squared error on a complete block is at most $e$ for binary digits and $3e$ for ternary digits. Each low block repeats at most once more than its full cycles because its multiplier is coprime to the base. Each high quotient has at most three preimages. These multiplicities bound the average sum of the four squared errors by $32m$. Since $64m\le s^2$, at least half of the indices have squared error sum at most $s^2$. For each, Cauchy's inequality bounds the distance of the shift's digit-sum difference from $z$ by $s$. A correction below $2^r$ exists by $W(s)$. Addition has no carries in either base and different shifts give different final numbers.

With $m=4r$ this gives $W(9s)$. Iterate and take the last such scale $s\le108(\lfloor\sqrt{k}\rfloor+1)$. With $m=\lfloor\log_2 3^{k-25s}\rfloor$ all the corrected shifts fit below $4^k$, and the count above follows.
