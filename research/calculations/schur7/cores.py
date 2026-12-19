"""Independent extension search via assumptions fixing selected six-color positions."""
from embed import *
import random
random.seed(1780)
def ps(a,c):return 1+7*a+c
def full(m,L,name='cadical195'):
 end=L-2*m
 f=Solver(name=name)
 E=L//3 if not L%3 else -1
 for i in range(1,end+1):
  D=range(7 if i>=m and i!=E else 6)
  f.add_clause([ps(i,c) for c in D])
  if i<m or i==E:f.add_clause([-ps(i,6)])
  for c,t in itertools.combinations(D,2):f.add_clause([-ps(i,c),-ps(i,t)])
 for i in range(1,end//2+1):
  for j in range(i,end-i+1):
   for c in range(6):
    f.add_clause([-ps(i,c),-ps(j,c),-ps(i+j,c)])
 for i in range(max(1,L-2*end),L//3+1):
  for j in range(max(i,L-i-end),(L-i)//2+1):
   k=L-i-j
   if i==j==k:continue
   for c in range(6):
    f.add_clause([-ps(i,c),-ps(j,c),-ps(k,c)])
   if i>=m:
    f.add_clause([-ps(x,6) for x in (i,j,k) if x!=E])
 return f
def drive(m,L,u,steps=85,conflicts=3000):
 q=full(m,L)
 print('full',m,L,q.nof_vars(),q.nof_clauses(),flush=True)
 hard=set(range(1,m))
 x=[-1]+u
 saved=[]
 for it in range(steps):
  a=sorted(hard)
  if it%3:
   random.shuffle(a)
  q.set_phases([ps(i,x[i])for i in range(1,m)])
  q.conf_budget(conflicts)
  z=q.solve_limited(assumptions=[ps(i,x[i]) for i in a])
  if z:
   V=set(q.get_model())
   w=[next(c for c in range(7)if ps(i,c) in V) if i<=L-2*m else 6 for i in range(1,L//2+1)]
   w+=w[::-1] if L%2 else w[-2::-1]
   if L%3==0:w[2*L//3-1]=6
   for c in range(7):
    t=bits(i+1 for i,a in enumerate(w)if a==c)
    assert not (sums(t)&t)
   print('FOUND',len(w),flush=True)
   open('hit-'+str(len(w))+'.json','w').write(json.dumps({'colors':w}))
   return True
  if z==None:
   print('unknown',it,len(a),q.accum_stats()['conflicts'],flush=True)
   break
  core=q.get_core()
  if not core: print('impossible',flush=True);break
  v={(i-1)//7 for i in core}
  if it%10==0:print(it,len(hard),len(core),min(v),max(v),flush=True)
  saved.append(v)
  freq=collections.Counter(i for w in saved[-10:]for i in w)
  best=sorted(v,key=lambda i:-freq[i]+random.random()*.45)
  hard.difference_update(best[:max(3,len(v)//9)])
 q.delete()
 return False
if __name__=='__main__':
 for m,L in [(546,1780),(546,1782),(540,1781),(540,1785),(535,1782),(541,1780),(536,1784)]:
  if drive(m,L,u0):break
