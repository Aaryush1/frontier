# A280864 — rigidity of the set of possible omissions

Write supp(x) for the distinct prime factors of a positive integer. The greedy rule has a unique infinite continuation. If it omits any positive integer at all, then:

* There is a finite nonempty set S of odd primes such that **every** positive integer with support different from S occurs. Only finitely many with support S occur.
* Every sufficiently large prime q makes its debut as q itself, immediately followed by 2q.
* Each large term whose support is S together with one more prime q must share q and at least one prime of S with the term immediately before it.
* For each q outside S, all sufficiently large pure powers of q start runs. If S contains more than one prime, all sufficiently large powers of each p in S instead end runs.

These are necessary conditions. The argument does not decide whether the set S exists.

## Existence and notation

Write R for the set of required prime factors for the next step and F for the forbidden ones. They are disjoint. At least one candidate is always available, since the product of R times any sufficiently large fresh prime has no forbidden divisor and has not been used. The least one determines the next term, so the recursion has a unique infinite continuation. All terms are distinct and positive, hence tend to infinity. Whenever a fixed candidate is eligible at arbitrarily late stages, it must occur, for otherwise it bounds the chosen term at each such stage.

Write B_i for the support of term i minus the support of term i−1. Starting with 1, 2 at indices 0, 1, we have B_0 empty and B_1={2}. Every run of a prime from its debut lasts two terms. Thus the support of term i is the disjoint union of B_(i−1) and B_i. At the next step R=B_i and F=B_(i−1). In particular, at any index whose term has pure prime power support {p}, there are two possibilities. If that term starts the run of p, then R={p} and F is empty for the next choice. If it ends the run, then R is empty and F={p}. Consequently whenever infinitely many powers of p occur, at least one of the following holds:

1. Every positive multiple of p occurs.
2. Every positive integer coprime to p occurs.

Indeed one of the two types occurs infinitely often, and the corresponding candidates are then eligible arbitrarily late.

## Even integers

There must be infinitely many different primes in the supports. Otherwise some pair (R,F) recurs infinitely often. Its required product times a prime outside the supports must occur by repeated eligibility, a contradiction.

At the first appearance of any new prime q>2, write r for the squarefree product of the required factors at this step. The number rq divides the chosen term and is an unused eligible candidate. Thus it is the chosen term. If r>1, then the next term has to be q, which is still unused, required and eligible. After that the only forbidden prime is q and nothing is required. Infinitely many such events force every candidate to occur, by taking q larger than that candidate.

Otherwise, every sufficiently large fresh prime q arrives as q alone. Its next term is exactly 2q, the least eligible unused multiple of q. At the following step only 2 is required and only q is forbidden. Taking q arbitrarily large forces every even number to occur.

## Common support

Suppose m is missing, with S=supp(m) minimal by inclusion among omissions. It is nonempty and consists of odd primes. Beyond some index every chosen term exceeds m. None can have support exactly S, because in that case m itself would be eligible and unused. Any sufficiently late term with support S ∪ {q}, q outside S, must have q in its preceding B_(i−1). Otherwise the current required factors are all in S, the forbidden ones avoid S, and m is eligible. And B_(i−1) must also contain some member of S. Otherwise the next required set is S and its forbidden set is {q}, again permitting m.

If S={p}, all sufficiently large terms of the form 2^a p^b, a,b≥1, must therefore end both prime runs. There are infinitely many such terms by the even argument. At the next step all integers coprime to 2p are eligible. Hence all of those appear. Every prime q other than p thus has infinitely many powers occurring, including q=2. Every multiple of each such q occurs by the pure power dichotomy, since m is coprime to q and does not occur. This gives the claim.

If S has size at least two, every power of every p in S occurs by minimality. All integers coprime to p must then occur by the dichotomy because m is a missing multiple. Hence each omission has support containing S. That implies all powers of every q outside S occur. Applying the dichotomy to each such q shows all multiples of q occur as well, so the support of any omission must equal S. The same reasoning forces the specified orientations of late pure powers.

Finally, two positive integers with the same prime support are interchangeable for eligibility. The ones that occur within each support class therefore form an initial segment in increasing numerical order. If omissions exist, they are precisely the tail of one odd support class.
