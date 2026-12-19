"""Check the small constants used in the A260194 LCM theorem."""
import math

def step(x, y, c):
    d = math.gcd(c, x+y)
    return y, d, c+d

x, y, c = 1, 1, 3
early = {1}
for n in range(4,28):
    x, y, c = step(x,y,c)
    early.add(y)
assert (x, y, c) == (2, 1, 57)
first = {}
for n in range(28,3064):
    x, y, c = step(x,y,c)
    first.setdefault(y,n)
assert early <= first.keys()
assert all(k in first for k in range(1,14))
print("First tail occurrences", sorted(first.items()))
for seed, length in ((1,20),(2,25),(3,20)):
    x,y,c=1,seed,0
    sums=[]
    for _ in range(length):
        sums.append(x+y)
        x,y,c=step(x,y,c)
    assert (x,y,c)==(2,1,57)
    assert all(math.lcm(*range(1,14)) % s == 0 for s in sums)
    print("Incoming",seed,"steps",length,"max sum",max(sums))
