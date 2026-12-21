// Direct, independent checks of the completion and counting lemmas.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Family = uint32_t;
using Row = unsigned;

struct Audit {
    int n;
    unsigned m;
    Family col[5]{};
    long long families = 0, links = 0, rows = 0, tight = 0, pairs = 0;
    explicit Audit(int n) : n(n), m(1u << n) {
        for (int i = 0; i < n; ++i)
            for (Row x = 0; x < m; ++x)
                if (x >> i & 1) col[i] |= 1u << x;
    }
    bool breadth3(Family F) const {
        for (Row T = 1; T < m; ++T) {
            if (popcount(T) != 4) continue;
            Row seen = 0;
            for (Family A = F; A; A &= A - 1) {
                Row t = countr_zero(A) & T;
                if (has_single_bit(t)) seen |= t;
            }
            if (seen == T) return false;
        }
        return true;
    }
    void check(Family F) {
        if (!(F >> (m - 1)) || !breadth3(F)) return;
        ++families;
        for (int i = 0; i < n; ++i) {
            Family B = F & ~1u & ~col[i];
            bool ok = true;
            for (int j = 0; j < n; ++j)
                if (!(B & ~col[j])) ok = false;
            if (!ok) continue;
            vector<Row> E;
            Row taken = 0;
            for (int j = 0; j < n; ++j) for (int k = 0; k < j; ++k) {
                if (B & ~col[j] & ~col[k]) continue;
                Row e = (1u << j) | (1u << k);
                if (e & taken) ok = false;
                E.push_back(e);
                taken |= e;
            }
            if (!ok || E.empty()) continue;
            ++links;
            pairs += E.size();
            int group[32]{};
            int net = 0;
            for (Family A = F & col[i]; A; A &= A - 1) {
                ++rows;
                Row U = countr_zero(A);
                Row done = U;
                int misses = 0, full = 0;
                for (auto e : E) {
                    if (!(U & e)) {
                        ++misses;
                        done |= e;
                    }
                    if ((U & e) == e) ++full;
                }
                assert(misses <= 2);
                assert(F >> done & 1u);
                group[done] += full - misses;
                net += full - misses;
            }
            for (auto t : group) assert(t >= 0);
            tight += net == 0;
            bool half = false;
            for (int j = 0; j < n; ++j)
                if ((taken >> j & 1) && 2 * popcount(F & col[j]) >= popcount(F)) half = true;
            assert(half);
        }
    }
    void visit(Row x, Family F) {
        while (x < m && (F >> x & 1u)) ++x;
        if (x == m) {
            check(F);
            return;
        }
        visit(x + 1, F);
        Family H = F;
        for (Family A = F; A; A &= A - 1) H |= 1u << (countr_zero(A) | x);
        visit(x + 1, H);
    }
    void run() {
        visit(1, 1u);
        cout << n << ' ' << families << ' ' << links << ' ' << pairs
             << ' ' << rows << ' ' << tight << '\n';
    }
};
int main() {
    cout << "points families pivots edges completed_rows zero_net\n";
    for (int n = 1; n <= 5; ++n) Audit(n).run();
}
