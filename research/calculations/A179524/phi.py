"""Reconstruct and verify the rational substitution in the proof of A179524(3)."""
import sympy as s
x = s.Symbol('x')
r = s.Symbol('r')

def red(p):
    t = s.Poly(s.expand(p), r)
    return s.rem(t, s.Poly(r * r - 5, r)).as_expr().expand() if not t.is_zero else s.S(0)

def f(x):
    return x * (x * x + 4 * x + 2 + r)
a, b, c, d = s.symbols('a b c d')
t = -5 * x
for i in range(2, 6):
    u = s.Symbol('u')
    h = t + u * x ** i
    v = red((s.diff(h, x) ** 2 * f(x) + 5 * f(h)).expand().coeff(x, i))
    den = v.coeff(u)
    v = red(-(v - u * den) * den.subs(r, -r) / red(den * den.subs(r, -r)))
    t += v * x ** i
    print(i, v)
u = red(((1 + c * x + d * x * x) ** 2 * t + 5 * x * (1 + a * x + b * x * x) ** 2).expand())
sol = s.solve([u.coeff(x, i) for i in range(2, 6)], [a, b, c, d], dict=True)

def clean(v):
    a, b = map(red, s.cancel(v).as_numer_denom())
    return red(a * b.subs(r, -r)) / red(b * b.subs(r, -r))
assert sol
for p in sol:
    p = {k: clean(v) for k, v in p.items()}
    print(p)
    n = (-5 * x * (1 + a * x + b * x * x) ** 2).subs(p)
    e = ((1 + c * x + d * x * x) ** 2).subs(p)
    w = s.diff(n, x) * e - s.diff(e, x) * n
    assert 0 == red(w ** 2 * f(x) + 5 * n * (n * n + 4 * n * e + (2 + r) * e ** 2) * e)
