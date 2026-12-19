From this directory run

    g++ -std=c++17 -O3 search.cpp -lgmp -o search && ./search 100000000

On 64-bit Linux with GMP this completed in 15.026s (exit 0, results.txt). No zeroless fortieth power arose among all 40,000,000 even bases between 2 and 100,000,000 inclusive excluding multiples of 5. The separate Lean argument excludes the other bases. For b≥4 the power has more than 16 digits. Compute b^4 then b^5 then perform three successive squarings of b^5 modulo 10^16. Each multiplication fits in a 128-bit unsigned integer because 10^32 < 2^128. Decode four groups of four digits with leading zero padding. If none has any zero, test the entire decimal expansion via GMP. Test b=2 directly. The full test was needed 9,930,064 times.

Compare python3 crosscheck.py and ./search 1000000 for a direct smaller test, both returning 400,000 bases, 99,333 full tests and no finding. This is a finite computation only.
