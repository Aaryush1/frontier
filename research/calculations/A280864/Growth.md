# A280864 additional necessary conditions

Use the notation of Coffee.md. Assume an omitted support S. At a sufficiently late step write r=prod(R), f=prod(F), and Q for the least prime absent from the entire history. The term is r m, with m≤Q because rQ is unused and eligible. Equality implies a fresh prime, hence r=1. The new block b=prod(B) divides m. Thus b≤Q at each step, and r,f≤Q by monotonicity. New primes always debut in increasing order, since any larger one would require m>Q.

If B misses S entirely, B nonempty, then b must already have been used by the end of that step. Otherwise b would be forced next, terminating B and permitting the omitted value at the following step. If b is even then 2b must also have been used by the same time, by the same argument. This rules out late free starts by even squarefree numbers coprime to S.

More generally, let d be a squarefree block coprime to S, with smallest prime h. Every sufficiently late term of support exactly supp(d) must have arisen via a proper required subset, hence is ≤dQ/h. At R of product d no d-smooth multiplier t>Q/h can have been used as d*t (except for finitely many initial terms). Since every such t is eligible, the chosen multiplier is strictly less than the smallest such t. In particular, until a pure power E=2^k starts freely, every R={2} step chooses a term strictly below E.

At this free E step, Q>E. Each sufficiently large prime q<Q already had q,2q and the next R={2} step selecting a distinct even <E. Hence π(Q)≤E/2+O(1), or Q=O(E log E) by the prime number theorem. The forbidden product F at E is odd and ≤Q, so contains at most one prime in (E/6,E/4) for large E. For every other prime q in that interval, 4q must already have been used because it is eligible and smaller than E.

## A stronger consequence if S={3}

Every such 4q forces an earlier term ≥15q. Indeed if 3q has already occurred, both primes had to end jointly at 3q, so the preceding term started both. Its required product d was coprime to 3q, and d=1 is impossible by the omitted value. Also d=2 is impossible, as that would require an R={2} choice ≥6q>E. Thus d≥5 and the preceding term was ≥15q.

If 3q has not occurred by 4q, inspect 4q's required product. It cannot be 2q, since then it terminates a block disjoint from S. It cannot be 1 either, for then the following term would require 2q with empty forbidden set. The candidate 2q was used at debut. The remaining possibilities up to the eligible unused 8q are 6q (starts only 3, immediately permitting the omission) and 8q (ends the block, also permitting the omission one step later). If it is 2, the next term is forced to be 3q, impossible by the joint-end rule. Therefore it is q. The preceding step started q with a required product d which now forbids 3 (else 3q would beat 4q), and d is odd since 4q is eligible. The case d=3 alone also permits the omission at the preceding step unless its forbidden set blocks 3, which is impossible when 3 is required. Thus d≥15 and the preceding term was ≥15q.

This forces the maximum term prior to each sufficiently large free power E to be at least (15/4−o(1))E by the prime number theorem. A matching upper bound is missing. The obstruction is concentrated on blocks divisible by 3 such as d=15, to which the smooth-multiplier bound does not apply. This is a partial argument only.
