# Reproducing the supplementary enumeration

Compile and run the checks in this directory with a C++17 compiler.

```sh
g++ -O3 -std=c++17 independent.cpp -o independent
for n in 56271 80519 867711; do ./independent "$n" 42 98 14; done
for n in 822335 3249407; do ./independent "$n" 18 38 18; done
g++ -O3 -std=c++17 square.cpp -o square
./square 100000000 0 7
```

The first program pairs the sums of two squares in both orders and compares the full weighted product to an integer square, with the estimated square root corrected by exact inequalities. Its expected summary is in `exact.log`.

The second program handles only $n\equiv7\pmod 8$. In this class the four squared residues must be $1,1,1,4$, so every coordinate is positive. Case 0 permutes the coefficients and coordinates of part 1. Cases 1 through 7 follow the triple list in part 3. Fix $x,y$ and write $xy=rh^2$ with $r$ squarefree. The required square condition holds exactly when $ax^2+by^2+cz^2=rk^2$ for some positive integer $k$. Enumerate the possible $k$ in increasing order, test whether the resulting $z^2$ is a square, and mark every admissible $n=x^2+y^2+z^2+w^2$. Lines beginning with `zero` list all omissions in this residue class. Histograms record the number of integers with 0–8 representations, omitting empty bins, and the first and last integer in each bin.
