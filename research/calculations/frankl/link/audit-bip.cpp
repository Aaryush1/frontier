// A separate enumeration for the complete bipartite link with two centers.
// Rows omitting the pivot are empty, either part, or the union of both.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint32_t;
constexpr Mask bit(int i) { return 1u << i; }

struct Bicheck {
    int q, n, m, L;
    static constexpr int H = 3;
    Mask spread[32]{};
    vector<array<Mask,4>> conflicts;
    long long accepted = 0, count = 0, flagged = 0, negative = 0, tight = 0;
    explicit Bicheck(int q) : q(q), n(2 + q), m(1 << n), L(m - 1 - H) {
        for (int r = 0; r < m; ++r) {
            spread[r] = bit(r) | bit(r | H) | bit(r | L) | bit(r | H | L);
        }
        for (int T = 0; T < m + m; ++T) {
            if (popcount(unsigned(T)) != 4) continue;
            int j = 0;
            array<Mask,4> c{};
            for (int i = 1; i <= m; i <<= 1) if (T & i) {
                if ((H & T) == i || (L & T) == i) c[j] = ~Mask(0);
                for (int r = 0; r < m; ++r) if (((m | r) & T) == i) c[j] |= bit(r);
                ++j;
            }
            conflicts.push_back(c);
        }
    }
    bool rank(Mask C) const {
        for (const auto &a : conflicts)
            if ((C & a[0]) && (C & a[1]) && (C & a[2]) && (C & a[3])) return false;
        return true;
    }
    void verify(Mask C) {
        if (!C) return;
        ++accepted;
        int k[2][32]{}, credits[2][32]{}, w[32]{};
        for (int i = 0; i < 2; ++i) {
            int best = 33;
            pair<int,int> pick{};
            for (int a = 4; a < m; a <<= 1) for (int b = a; b < m; b <<= 1) {
                int loss = 0;
                for (Mask R = C; R; R &= R - 1)
                    loss += !(countr_zero(R) & (a | b | (1 << i)));
                if (loss < best) {
                    best = loss;
                    pick = {a,b};
                }
            }
            auto [a,b] = pick;
            int used = -1;
            for (Mask R = C; R; R &= R - 1) {
                int r = countr_zero(R);
                k[i][r] = bool(r & a) + bool(r & b);
                if (k[i][r] == 0 && !(r >> i & 1)) {
                    int trace = r & L;
                    if (used != -1) assert(trace == used);
                    credits[i][trace] = 1;
                    used = trace;
                }
            }
            flagged += used != -1;
        }
        int total = 0, adjusted = 0;
        for (Mask R = C; R; R &= R - 1) {
            ++count;
            int r = countr_zero(R), t = r & L;
            int centers = popcount(unsigned(r & H));
            int raw = 2 * centers + k[0][r] + k[1][r] - 4;
            total += raw;
            w[r] = t == L ? 0 : raw + (credits[0][t] + credits[1][t]) * centers;
            adjusted += w[r];
        }
        Mask seen = 0;
        for (Mask R = C; R; R &= R - 1) {
            int r = countr_zero(R);
            if (w[r] >= 0) continue;
            ++negative;
            int y = r | H;
            assert((C & bit(y)) && !(seen & bit(y)) && w[y] >= -w[r]);
            seen |= bit(y);
        }
        assert(0 <= adjusted && adjusted <= total);
        tight += total == 0;
    }
    void visit(int k, Mask C) {
        while (k < m && (C & bit(k))) ++k;
        if (k == m) {
            verify(C);
            return;
        }
        visit(k + 1, C);
        Mask X = C | spread[k];
        for (Mask R = C; R; R &= R - 1) X |= spread[k | countr_zero(R)];
        if (rank(X)) visit(k + 1, X);
    }
    void run() {
        visit(0, 0);
        cout << q << ' ' << accepted << ' ' << count << ' ' << flagged
             << ' ' << negative << ' ' << tight << '\n';
    }
};
int main() {
    cout << "leaves families rows flagged negative tight\n";
    for (int q = 1; q <= 3; ++q) Bicheck(q).run();
}
