"""Check the proposed A079727 rectangular identity and its ingredients.

Usage: python3 verify.py [maximum prime]. Only the standard library is used.
The finite assertions test examples. They do not prove the conjecture.
"""
from fractions import Fraction
from math import comb, isqrt
import sys


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify(p):
    m, N = p // 2, p*p // 2
    modulus = p**4
    exact = p < 25
    cubes = []
    c = 1
    for i in range(N + 1):
        cubes.append(c**3 if exact else pow(c, 3, modulus))
        c = c * (4*i+2) // (i+1)
    assert c == comb(2*(N+1), N+1)

    def moments(limit):
        return tuple(sum(i**k*cubes[i] for i in range(limit+1)) for k in range(3))

    g, h, k = moments(m)
    G, H, K = moments(N)
    assert G % modulus == p*p
    if p == 3:
        return
    assert g % p**2 == h % p == K % p**2 == H % p**3 == 0
    assert k % p != 0
    a = 63*k + 32*h + 16*g
    left = a*G + (32*g-63*h)*H + 63*g*K
    if exact:
        right = 8*p**3*cubes[m]*sum(Fraction(cubes[j], m+j+1) for j in range(N+1))
        right += 8*p**6*cubes[N]*sum(Fraction(cubes[i], N+i+1) for i in range(m+1))
        assert left == right
    L = sum(pow(i, -1, p) for i in range(1, m+1))
    boundary = 0
    for t in range(m+1):
        assert (cubes[p*t] - cubes[t]) % p**2 == 0
        B = cubes[m]*cubes[p*t+m]
        assert (B-cubes[t]*(1-6*p*(t+1)*L)) % p**2 == 0
        boundary += 8*p**2*B*pow(t+1, -1, p**2)
    assert (left - boundary) % modulus == (boundary - p*p*a) % modulus == 0


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 131
    checked = []
    for p in range(3, limit+1):
        if p % 7 in (3, 5, 6) and prime(p):
            verify(p)
            checked.append(p)
    print('Primes checked:', checked)
