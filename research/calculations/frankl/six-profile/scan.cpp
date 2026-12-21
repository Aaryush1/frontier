// Six-petal certificate checker. C++17, one thread, no libraries required.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

namespace certificate {
using namespace std;

constexpr int n = 6;
constexpr int maxpeers = 17;
constexpr int all = (1 << n) - 1;
constexpr int scale = 1200000;
using Petals = array<int,n>;
int pop(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
[[noreturn]] void fail(string message) {
    cerr << "ERROR " << message << endl;
    exit(1);
}
void require(bool ok, string message) {
    if (!ok) fail(message);
}
int full(const Petals& P) {
    return accumulate(P.begin(), P.end(), 0, bit_or<int>());
}
long long matrices = 0, extensions = 0, checks = 0;
map<string, Petals> profiles;

// Each chosen column splits the row classes fixed by all earlier columns.
// Within each class we arrange its ones first. The lexicographically greatest
// resulting sequence of column masks is a canonical form.
string canonical(vector<int> cols, const vector<int>& parts) {
    if (cols.empty()) return {};
    int best = -1;
    vector<int> choices;
    int prev = -1;
    for (int j = 0; j < int(cols.size()); ++j) {
        int c = cols[j];
        if (c == prev) continue;
        prev = c;
        int code = pop(c);
        for (int h : parts) {
            int hits = pop(c & h);
            code = ((code << hits) | ((1 << hits) - 1)) << (pop(h) - hits);
        }
        if (code > best) {
            best = code;
            choices.clear();
        }
        if (code == best) choices.push_back(j);
    }
    string tail;
    for (int j : choices) {
        int c = cols[j];
        vector<int> split;
        for (int h : parts) {
            if (h & c) split.push_back(h & c);
            if (h & ~c) split.push_back(h & ~c);
        }
        vector<int> rest = cols;
        rest.erase(rest.begin() + j);
        tail = max(tail, canonical(rest, split));
    }
    return static_cast<char>(best & all) + tail;
}
string key(const Petals& P) {
    vector<int> cols;
    for (int b = 1; b <= full(P); b <<= 1) {
        int c = 0;
        for (int i = 0; i < n; ++i) if (P[i] & b) c |= 1 << i;
        if (c) cols.push_back(c);
    }
    return canonical(cols, {all});
}

struct State {
    Petals rows{};
    int cols[maxpeers]{};
    int k = 0, used = 0, singles = 0;
};

// Take columns in decreasing size, breaking ties by decreasing bit mask.
// The partial rows are lexicographically ordered from high to low bits.
void enumerate(State A, int m, int upper) {
    int left = m - A.k, demand = 4*n - A.used;
    if (!left) {
        if (demand) return;
        int disjoint = 0;
        for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
            if (A.rows[i] == A.rows[j]) return;
            if (!(A.rows[i] & A.rows[j])) ++disjoint;
        }
        if (2*A.singles + disjoint >= 48) return;
        ++matrices;
        profiles.emplace(key(A.rows), A.rows);
        return;
    }
    if (demand > left*upper || demand < left) return;
    int may = 0, must = 0, tied = 0;
    for (int i = 0; i < n; ++i) {
        int r = 4 - pop(A.rows[i]);
        if (r > left) return;
        if (r) may |= 1 << i;
        if (r == left) must |= 1 << i;
        if (i && A.rows[i] == A.rows[i-1]) tied |= 1 << (i-1);
    }
    int lower = (demand + left - 1) / left;
    for (int c = may; c; c = (c-1)&may) {
        int d = pop(c);
        if ((must & ~c) || d < lower || d > upper || demand-d < left-1) continue;
        if (tied & c & ~(c>>1)) continue;
        if (A.k && d == upper && c > A.cols[A.k-1]) continue;
        State B = A;
        bool good = true;
        for (int i = 0; i < A.k; ++i) {
            int j = pop(c & A.cols[i]);
            if (j > 2) {good = false; break;}
            B.singles += (j == 1);
        }
        if (!good || 2*B.singles >= 48) continue;
        B.cols[B.k++] = c;
        B.used += d;
        for (int i = 0; i < n; ++i) if ((c >> i) & 1) B.rows[i] |= 1 << A.k;
        // Remaining demand of one peer on all future peers. An odd
        // demand forces a pair contained in exactly one petal.
        int odd = 0;
        for (int j = 0; j < B.k; ++j) {
            int need = 0;
            for (int i = 0; i < n; ++i) if ((B.cols[j] >> i) & 1)
                need += 4 - pop(B.rows[i]);
            if (need > 2*(left-1)) {good = false; break;}
            odd += need & 1;
        }
        if (good && 2*(B.singles + odd) < 48) enumerate(B, m, d);
    }
}

struct Pay {int s, y, weight;};
using Plan = vector<Pay>;

// Final acceptance uses only exact integer tests. This routine is independent
// of the subsequent numerical search. None of the latter's bounds are trusted.
bool validate(const Petals& P, const Plan& plan) {
    int X = full(P);
    vector<vector<Pay>> payments(1+X);
    vector<long long> sent(1+X);
    for (auto p : plan) {
        if (p.weight < 0 || p.weight > scale || p.s < 0 || p.s > X ||
            p.y <= 0 || p.y > X || (p.s & p.y)) return false;
        bool actual = false;
        for (int a : P) {
            int z = a & ~p.s;
            if (z == p.y) actual = true;
            else if (!(z & ~p.y)) return false;
        }
        if (!actual) return false;
        sent[p.s] += p.weight;
        payments[p.s|p.y].push_back(p);
    }
    long long tested = 0;
    for (int t = 0; t <= X; ++t) {
        int H = -1;
        for (int a : P) if (!(a & ~t)) H &= a;
        if (H < 0) {
            if (sent[t] != scale) return false;
            continue;
        }
        for (auto p : payments[t]) if (p.y & ~H) return false;
        if (payments[t].empty()) continue;
        for (int Y = H; Y; Y = (Y-1)&H) {
            for (int Z = Y; ; Z = (Z-1)&Y) {
                long long hits = 0;
                for (auto p : payments[t])
                    if (!(p.y & ~Y) && !(Z & ~p.y)) hits += p.weight;
                if (hits * (1 + pop(Z)) > scale * (pop(Y) + (Z != 0))) return false;
                ++tested;
                if (!Z) break;
            }
        }
    }
    extensions += plan.size();
    checks += tested;
    return true;
}

struct Edge {int s,y; double x,ratio;};
struct Limit {vector<int> edges; int a,b;};
Plan discover(const Petals& P) {
    int X = full(P);
    vector<vector<int>> out(1+X);
    vector<Edge> E;
    vector<Limit> L;
    for (int t = 0; t <= X; ++t) {
        int H = -1;
        for (int a : P) if (!(a & ~t)) H &= a;
        if (H <= 0) continue;
        int start = E.size();
        for (int y = H; y; y = (y-1)&H) {
            out[t-y].push_back(E.size());
            E.push_back({t-y, y, 0, 0});
        }
        for (int Y = H; Y; Y = (Y-1)&H) {
            for (int Z = Y; ; Z = (Z-1)&Y) {
                Limit b{{}, pop(Y)+(Z!=0), pop(Z)+1};
                for (int i = start; i < int(E.size()); ++i)
                    if (!(E[i].y & ~Y) && !(Z & ~E[i].y)) b.edges.push_back(i);
                if (int(b.edges.size())*b.b >= b.a) L.push_back(move(b));
                if (!Z) break;
            }
        }
    }
    for (auto& e : E) e.x = 1.0/out[e.s].size();
    for (int it = 0; it < 200; ++it) {
        for (auto& e : E) e.ratio = 0;
        for (auto& b : L) {
            double sum = 0;
            for (int i : b.edges) sum += E[i].x;
            double r = sum*b.b/b.a;
            for (int i : b.edges) E[i].ratio = max(E[i].ratio, r);
        }
        double worst = 10;
        for (auto& v : out) if (!v.empty()) {
            double u = 0;
            for (int i : v) u += E[i].x/E[i].ratio;
            worst = min(worst,u);
        }
        if (worst >= .9999) {
            Plan plan;
            bool complete = true;
            for (auto& v : out) if (!v.empty()) {
                int left = scale;
                for (int i : v) {
                    auto e = E[i];
                    double z = scale*e.x/e.ratio + .000001;
                    if (!(z >= 0 && z < 2*scale)) fail("bad proposal");
                    int w = v.size()==1 ? scale : min(left,int(z));
                    if (w) plan.push_back({e.s,e.y,w});
                    left -= w;
                }
                if (left) {complete = false; break;}
            }
            if (complete && validate(P,plan)) return plan;
        }
        for (auto& v : out) if (!v.empty()) {
            double sum = 0;
            for (int i : v) sum += E[i].x/E[i].ratio;
            for (int i : v) {
                auto& e = E[i];
                e.x = 0.2*e.x + 0.8*e.x/(e.ratio*sum);
            }
        }
    }
    return {};
}
int weighted() {
    int count;
    require(bool(cin >> count) && 0 <= count && count < int(profiles.size()), "weighted count");
    for (int j = 0; j < count; ++j) {
        Petals P;
        for (int& x : P) {
            require(bool(cin >> x) && x > 0 && x < (1<<maxpeers) && pop(x)==4, "weighted petal");
        }
        require(set<int>(P.begin(),P.end()).size()==n,"weighted petals not distinct");
        require(profiles.erase(key(P))==1,"weighted identifier");
    }
    return count;
}
int run() {
    for (int m = 7; m <= maxpeers; ++m) {
        enumerate({},m,(2*m-2)/3);
        cout << "through " << m << " peers, " << matrices << " matrices, "
             << profiles.size() << " profiles" << endl;
    }
    size_t completed = weighted();
    cout << "weighted certificates " << completed << endl;
    for (auto& item : profiles) {
        if (discover(item.second).empty()) {
            cerr << "unsolved";
            for (int x : item.second) cerr << ' ' << x;
            cerr << endl;
            return 1;
        }
        if (++completed % 2000 == 0) cout << "verified " << completed << " profiles" << endl;
    }
    cout << "complete " << completed << " profiles " << extensions
         << " positive transfers " << checks << " budget checks" << endl;
    return 0;
}
}
int main() { return certificate::run(); }
