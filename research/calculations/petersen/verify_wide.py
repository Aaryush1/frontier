"""Reject empty boundary tables only after exhibiting an unavoidable bridge."""
from collections import Counter
from verify import read,blocked
a=open('wide/unrealized.txt').read().splitlines()
s=Counter()
for g in a:
    n,e,st=read(g)
    b=blocked(n,e,st)
    assert b,(g,st)
    s[n]+=1
print('Empty boundary tables with forced bridges',sorted(s.items()))
