"""Lift an arbitrary 6-color base of length 444 via a 4n+2 weak Schur repair.
All n=2 mod4 take new 6. The colors of 4d are A[d]. Odd n come uniquely
from |4j+1| for -445 <= j <= 444. Conflict-free iff B[j] and B[j+d]
are never both A[d]. All 444 distances matter, including B[0].
"""
import sys,json,math,collections,time
sys.path.insert(0,'../repair/lib')
from pysat.solvers import Solver
def read(path):
 return [9]+list(map(int,''.join(open(path).read().split())))
a0=read('../Ese545.txt')
a1=[9]+json.load(open('../base.json'))['colors'][:536]
a2=read('../template/6-lower-538.txt')
allA=[a0,a1,a2]
def verify(A):
 assert len(A)>444 and min(A[1:445])>=0 and max(A[1:445])<6
 assert all(A[x]!=A[y] or A[x]!=A[x+y] for x in range(1,223)for y in range(x,445-x))
def emit(A,B):
 n=1779
 w=[]
 for x in range(1,n+1):
  if x%4==2:v=6
  elif x%4==0:v=A[x//4]
  else:
   j=(x-1)//4 if x%4==1 else -(x+1)//4
   v=B[(j+445)%len(B)]
  w.append(v)
 for i in range(n):
  for j in range(i,n-1-i):
   assert w[i]!=w[j] or w[i]!=w[i+j+1],(i+1,j+1)
 json.dump({'colors':w},open('winner.json','w'))
 print('FOUND',len(A),len(B),flush=True);sys.exit(0)
def var(i,c):return 6*i+c+1
def test(A,m=890,cap=3500,solver='cd19',hints=True,fix=0,delta=1):
 verify(A)
 with Solver(name=solver) as q:
  for i in range(m):q.add_clause([var(i,c)for c in range(6)])
  for d in range(1,445):
   c=A[d]
   for i in range(m-d if m==890 else m):
    q.add_clause([-var(i,c),-var((i+d)%m,c)])
  if hints:
   q.set_phases([var(i,A[(i+delta)%len(A)])for i in range(m)if (i+delta)%len(A)])
  for i in range(fix):q.add_clause([var(i,A[(i+delta)%len(A)])])
  q.conf_budget(cap)
  r=q.solve_limited()
  if r:
   M=set(q.get_model())
   B=[next(c for c in range(6)if var(i,c) in M)for i in range(m)]
   emit(A,B)
  return ('timeout'if r==None else 'unsat'),q.accum_stats()['conflicts']
if __name__=='__main__':
 for f in [300,0]:
  for k,A in enumerate(allA):
   for m in [890,len(A),len(A)+1,len(A)-1]:
    t=time.monotonic();print(k,m,f,*test(A,m,3500,fix=f),round(time.monotonic()-t,3),flush=True)
