"""Independent cross-check of the single-change obstruction.
No symmetry, domain propagation, or at-most-one clauses. A positive assignment
can always be thinned to one true color at each position.
"""
from audit import audit
from inspectbase import read
from pysat.solvers import Solver
import sys,time
a=read('pal1780.json')
n=len(a)-1
T=int(sys.argv[1])
def opts(i):
 u=[0]*7
 for x in range(1,i//2+1):
    if a[x]==a[i-x]:u[a[x]]+=1
 for x in range(1,n-i+1):
    if x==i or a[x]==a[i+x]:u[a[i+x]]+=1
 return [c for c,x in enumerate(u)if x<=T or c==a[i]]
def lit(i,c):return 7*(i-1)+1+c
d=[[]]+[opts(i)for i in range(1,n+1)]
with Solver(name='m22') as q:
 for i in range(1,n+1):
    q.add_clause([lit(i,c)for c in d[i]])
 for x in range(1,n//2+1):
    for y in range(x,n+1-x):
        for c in d[x]:
            if c in d[y] and c in d[x+y]:
                q.add_clause([-lit(x,c),-lit(y,c),-lit(x+y,c)])
 q.conf_budget(30000)
 print('m22',T,q.nof_vars(),q.nof_clauses(),flush=True)
 z=q.solve_limited()
 print('m22',T,'SAT',z,q.accum_stats(),flush=True)
 if z:
    import json
    M=set(q.get_model())
    b=[-1]+[next(c for c in d[i]if lit(i,c)in M)for i in range(1,n+1)]
    assert not audit(b)
    json.dump({'colors':b[1:]},open('found-costcheck.json','w'))
