# A260194 second parallel run

Primary writeup in research/attempts/oeisa260194.conjecture/20261219-aaryush1-41e211. The proof uses a Chinese remainder shift and a backward divisibility obstruction to force a reset at any sufficiently large translated origin N satisfying specific congruences. If the jumps are bounded, 73,1,2 occurs infinitely often. The numerical part can be rerun with

    g++ -O3 -std=c++20 verify.cpp -o /tmp/a260194v && /tmp/a260194v

The C++ asserts passed, and Frontier leaves writeups unchecked. No Lean proof or universal coverage is claimed. For an independent check, compile independent.cpp with assertions enabled, and run it.

## Additional computation

    g++ -O3 -std=c++20 replay.cpp -o /tmp/a260194r && /tmp/a260194r 100000

With B=100000, if jumps are eventually at most B, the word 73,1,74 occurs infinitely often as well. This is separate from the writeup and uses the following finite test. Let C=241160064. Choose arbitrarily large N congruent to -C on both 37 and 73 powers up to 2B, and to 0 on all other prime powers up to 2B. Then g(z,t)=gcd(N+z,t) for t≤2B. For the first term N−r at least N−B, its incoming jump y satisfies B−y<r≤B and y divides N−r. These determine r uniquely for each y from 1 to B. The previous jump x divides N−r−y and is coprime to y. The program computes N modulo each candidate x and enumerates all 198953 possible triples via divisor tables. It merges identical states and advances each until the reset at N+57 or a contradiction to B. Every surviving path reached the reset. The replay check establishes no pair sum divisible by 37 or 73 before the target from index 28. At N+C the next three jumps are 73,1,74. No general B result here.

Next target is extending the analytic argument to two exceptional primes. The issue is that a predecessor coprime to 73 may be divisible by 37. Another route is to use the same one-prime lemma with a different exceptional prime and the first compatible pair sum. The proof does not establish an exact jump in the case of unbounded jumps.
