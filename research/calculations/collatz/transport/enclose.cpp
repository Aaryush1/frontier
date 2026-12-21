// Positive integer approximations to the ternary probability recurrence.
// All interval endpoints in the output are numerators over Q = 2^61.
// The enclosure is certified by checking the residual at every residue.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
constexpr U Q = U(1) << 61;

static void require(bool p) {
    if (!p) throw std::logic_error("failed internal bound");
}

static U narrow(Wide x) {
    require(x < (Wide(1) << 64));
    return U(x);
}

int main(int argc, char** argv) {
    const int levels = argc > 1 ? std::stoi(argv[1]) : 16;
    require(1 <= levels && levels <= 16);
    std::vector<U> previous{Q};
    U error = 0;
    std::cout << "k,modulus,e,peak_lo,peak_hi,odd_site,cert_lo,cert_hi\n";
    for (int k = 1; k <= levels; ++k) {
        const U N = 3 * previous.size();
        std::vector<U> at(N);
        auto source = [&](U y) -> U {
            return y % 3 == 2 ? 3 * previous[(2 * y / 3) % previous.size()] : 0;
        };
        // Move backwards around the powers of two. The exact solver need
        // not be trusted, since all N defining equations are tested below.
        const U period = 2 * (N / 3);
        U y = 1, value = 0;
        for (U i = 0; i < period + 32; ++i) {
            y = (y & 1) ? (y + N) / 2 : y / 2;
            value = (value + source(y)) / 4;
            if (i >= 32) at[y] = value;
        }
        U residual = 0;
        for (U a = 0; a < N; ++a) {
            U rhs = at[(2 * a) % N] + source(a);
            require(4 * at[a] <= rhs);
            residual = std::max(residual, rhs - 4 * at[a]);
        }
        error += (residual + 2) / 3;
        require(error <= 2 * U(k));
        U largest = 0, runner = 0, site = 0;
        Wide head = 0;
        for (U a = 1; a < N; a += 2) {
            U term = narrow(Wide(at[a]) * N / (a * a));
            head += term;
            if (term > largest) {
                runner = largest;
                largest = term;
                site = a;
            } else {
                runner = std::max(runner, term);
            }
        }
        // The peak occurs at an odd site by odd_peak. Outside the first
        // period scores are no larger than at their positive representative.
        // If an odd site is outside the first period, its representative
        // may be even. Repeated halving only increases the score.
        U e_peak = N * error + 1;
        require(largest > runner + e_peak);
        U cert = narrow(head + 3 * Q / N);
        U e_cert = 2 * N * error + N + 1;
        std::cout << k << ',' << N << ',' << error << ',' << largest << ','
                  << narrow(Wide(largest) + e_peak) << ',' << site << ','
                  << cert << ',' << narrow(Wide(cert) + e_cert) << '\n';
        previous.swap(at);
    }
}
