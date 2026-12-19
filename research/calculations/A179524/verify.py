"""Compare all coefficients in the Clausen identity at odd primes from 11 to 97."""
from math import comb
from sympy import primerange

def test(p):
    m = (p - 1) // 2
    q = p * p
    a = [1]
    b = [1]
    for i in range(p - 1):
        s = pow(2, -1, q) * -p
        j = i + s
        a.append(a[-1] * (2 * j + 1) * (4 * j + 1) * (4 * j + 3) * pow(32 * (j + 1) ** 3, -1, q) % q)
        b.append(b[-1] * (4 * j + 1) * (4 * j + 3) * pow(16 * (i + 1) * (j + 1), -1, q) % q)
    lhs = [0] * (2 * p - 1)
    rhs = lhs[:]
    for i in range(p):
        for j in range(p):
            lhs[i + j] += b[i] * b[j]
            rhs[i + j] += a[i] * 4 ** i * comb(i, j) * (-1) ** j
    assert all(((x - y) % q == 0 for x, y in zip(lhs, rhs))), p
    assert all((x == 0 for x in a[m + 1:]))
    assert all((x == 0 for x in b[p - 1 - m // 2 + 1:]))
for p in primerange(11, 100):
    test(p)
print('Checked every prime from 11 through 97.')
