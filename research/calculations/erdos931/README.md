# Erdős 931, exists-prime variant

Local exploratory result for `erdos931.erdos-931.variants.exists-prime`, an open Frontier proof problem with zero prior attempts at this checkout. No Frontier verdict. No claim of novelty.

**Reduction.** Suppose the products have equal prime supports but [n₁,n₂] has no prime. Since n₂ ≥ n₁ + 3, n₁ must exceed 2. Let p be the preceding prime and q the first prime after n₂. The entire second interval ends before q. Otherwise q divides its product and cannot divide the first product whose positive terms are all less than q. Thus both blocks are in [p+2,q−1]. For each prime factor of either block there is a multiple in each block. The two multiples are distinct and at distance at most m = q−p−3. The factor therefore cannot exceed m. A counterexample requires *two disjoint triples* in this interval, each with all prime factors at most m. The equality of supports imposes this restriction regardless of how long the two blocks are.

**Finite test.** From this directory run `g++ -std=c++17 -O3 gap.cpp -o gap && ./gap`. The sieve visits increasing primes, overwriting multiples with the latest prime divisor. At prime q, all entries below q already give their exact greatest prime factors. It checks consecutive prime gaps until q exceeds 100,000,000, covering every hypothetical counterexample with n₁ ≤ 100,000,000 even if n₂ is larger. There is not even one eligible triple. The closest triple in gaps of capacity at least six starts at 1330, with largest prime factor 37 versus allowed 31. See result.txt.

**Next.** Formalize the reduction in Lean, or use segmented prime sieving combined with enumeration of smooth triples for the largest allowed gap. The result does not settle the unrestricted problem.
