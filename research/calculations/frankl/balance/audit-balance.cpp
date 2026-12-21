// Exhaustive checks for families on at most five active points.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using Mask = uint32_t;

struct Audit {
  int n, m;
  Mask column[5]{};
  long long families = 0, thin = 0, checks = 0, small = 0, triples = 0;
  explicit Audit(int n) : n(n), m(1 << n) {
    for (int i = 0; i < n; ++i)
      for (int x = 0; x < m; ++x)
        if ((x >> i) & 1) column[i] |= 1u << x;
  }
  bool breadth(Mask F, int k) const {
    for (int T = 1; T < m; ++T) {
      if (popcount(unsigned(T)) != k + 1) continue;
      int covered = 0;
      for (Mask A = F; A; A &= A - 1) {
        int s = countr_zero(A) & T;
        if (has_single_bit(unsigned(s))) covered |= s;
      }
      if (covered == T) return false;
    }
    return true;
  }
  void verify(Mask F) {
    if (!(F >> (m - 1))) return;
    ++families;
    Mask B = F & ~1u;
    int largest = 0;
    for (int i = 0; i < n; ++i)
      largest = max(largest, popcount(column[i] & B));
    if (breadth(B, 2)) {
      ++thin;
      assert(3 * largest >= 2 * popcount(B));
      if (largest < popcount(B)) {
        int best = -1;
        for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
          if (!(B & ~column[i] & ~column[j]))
            best = max(best, popcount(B & column[i] & column[j]));
        assert(3 * best >= popcount(B));
        for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
          if (B & ~column[i] & ~column[j]) continue;
          if (popcount(B & column[i] & column[j]) != best) continue;
          ++checks;
          assert(popcount(B & column[i] & ~column[j]) <= best);
          assert(popcount(B & ~column[i] & column[j]) <= best);
        }
      }
    }
    if (!breadth(B, 3)) return;
    int minimum = n;
    for (Mask A = B; A; A &= A - 1)
      minimum = min(minimum, popcount(unsigned(countr_zero(A))));
    if (minimum <= 3) {
      ++small;
      triples += (minimum == 3);
      assert(2 * largest >= popcount(F));
    }
  }
  void enumerate(int x, Mask F) {
    while (x < m && ((F >> x) & 1)) ++x;
    if (x == m) {
      verify(F);
      return;
    }
    enumerate(x + 1, F);
    Mask U = F;
    for (Mask A = F; A; A &= A - 1) U |= 1u << (countr_zero(A) | x);
    enumerate(x + 1, U);
  }
  void run() {
    enumerate(1, 1u);
    cout << n << ' ' << families << ' ' << thin << ' ' << checks << ' '
         << small << ' ' << triples << '\n';
  }
};
int main() {
  cout << "points families breadth2 maximizing_pairs breadth3_min_le3 breadth3_min_eq3\n";
  for (int n = 1; n <= 5; ++n) Audit(n).run();
}
