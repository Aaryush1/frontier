import json,ctypes as c,sys,time,os
from glob import glob
from collections import Counter
sys.path.insert(0,'../repair/lib')
from pysat.solvers import Solver
lib=c.CDLL('./colorloss.so')
N=1779
buf=(c.c_int*23000000)()
D=(c.c_uint8*(N+1))()
phase=(c.c_int*(N+1))()
def seed(P):
 return ''.join(map(str,json.load(open('../repair/pal%d.json'%P if P<1787 else 'v%d.json'%P))['colors'])).encode()
def initialize(P,k):
 a=seed(P);assert len(a)==P-1 and __import__('math').gcd(P,k)==1
 lib.init(a,P,k)
def boundary(lo=0,hi=250):
 while lo<hi:
  m=(lo+hi)//2
  s=lib.reduce(m,D,None,None)
  if s<0:lo=m+1
  else:hi=m
 return lo
def test(P,k,cap,budget=2000):
 count=lib.reduce(cap,D,buf,phase)
 if count<0:return 'up',0,0
 with Solver(name='cd19') as q:
  cnf=buf[:count];j=0
  while j<count:
   t=cnf.index(0,j);q.add_clause(cnf[j:t]);j=t+1
  q.set_phases([x for x in phase if x]);q.conf_budget(budget)
  z=q.solve_limited()
  if z:
   M=set(q.get_model())
   w=[next(c for c in range(7) if (D[i]==1<<c or (D[i]>>c&1 and 7*i+c in M))) for i in range(1,N+1)]
   for i in range(N):
    for j in range(i,N-1-i):
     assert w[i]!=w[j] or w[i]!=w[i+j+1]
   print('FOUND',P,k,cap,flush=True)
   json.dump({'colors':w},open('winner.json','w'));sys.exit(0)
  return ('unsat' if z==False else 'timeout'),count,q.accum_stats()['conflicts']
def inspect(P,k,extra,budget):
 initialize(P,k)
 d=boundary()
 for x in extra:
  t=time.monotonic()
  res=test(P,k,d+x,budget=budget)
  print(P,k,d,d+x,*res,round(time.monotonic()-t,3),flush=True)
  if res[0]=='timeout':break
if __name__=='__main__':
 for p,k in [(1780,1),(1781,1),(1785,179),(1783,623),(1783,179),(1785,832),(1785,416),(1788,25),(1844,1)]:
  inspect(p,k,[0,2,4,6,8,10,13,17],2500)
