# Eser's length-545 six-colour word, midpoint reflection, optional sparse prefix recolouring.
import sys,os,time,collections,itertools,json
sys.path.insert(0,'repair/lib')
from pysat.solvers import Solver
from fit import *
u0=list(map(int,open('Ese545.txt').read().strip()))
def build(u,m,L,b=0,free=(),name='cadical195'):
 q=Solver(name=name)
 end=L-2*m
 a=[-1]+u[:m-1]
 free=set(free)|set(range(m-b,m))
 S=[{i for i in range(1,m) if i not in free and a[i]==c} for c in range(7)]
 E=[{x+y for x in s for y in s}for s in S]
 d={i:list(range(6 if i<m else 7))for i in sorted(free|set(range(m,end+1)))}
 for x in d:
  d[x]=[c for c in d[x]if x not in E[c] and L-x not in E[c] and x*2 not in S[c] and (x*3!=L) and L-x-x not in S[c] and (x>=m or not any((x+y in S[c])for y in S[c]))]
 def vid(i,c):return 1+7*i+c
 for i,D in d.items():
  q.add_clause([vid(i,c) for c in D])
  for c,t in itertools.combinations(D,2):q.add_clause([-vid(i,c),-vid(i,t)])
 for i,j in itertools.combinations_with_replacement(d,2):
  for c in set(d[i])&set(d[j]):
   vv=[-vid(i,c),-vid(j,c)]
   if j-i in S[c] or i+j in S[c] or L-i-j in S[c]:
    q.add_clause(vv)
   else:
    if i+j in d and c in d[i+j]:q.add_clause(vv+[-vid(i+j,c)])
    k=L-i-j
    if k>=j and k in d and c in d[k]:q.add_clause(vv+[-vid(k,c)])
 q.set_phases([vid(i,a[i]) for i in d if i<m])
 return q,d
def decode(u,m,L,d,model):
 w=u[:m-1] + [6]*(L//2-m+1)
 M=set(model)
 for x,D in d.items():
  w[x-1]=next(c for c in D if 1+7*x+c in M)
 if L%2:w+=w[::-1]
 else:w+=w[-2::-1]
 assert len(w)==L-1
 for c in range(7):
  A=bits(i+1 for i,t in enumerate(w) if c==t)
  assert (sums(A)&A)==0
 return w
def run(m,L,b=0,free=(),budget=None,name='cadical195',u=u0):
 time0=time.time()
 q,d=build(u,m,L,b,free,name)
 if budget:q.conf_budget(budget);v=q.solve_limited()
 else:v=q.solve()
 dt=time.time()-time0
 if v:
  w=decode(u,m,L,d,q.get_model())
  out='candidate-%d.json'%(L-1)
  open(out,'w').write(json.dumps({'colors':w}))
 print(m,L,b,len(free),v,q.accum_stats()['conflicts'],'%.3f'%dt,flush=True)
 q.delete()
 return v
if __name__=='__main__':
 for L in range(1780,1820):
  if L%3 and run(546,L,budget=5000):break
