"""Search for numerical Lean certificates at size and multiplicity five."""
from pathlib import Path
import sys
sys.path.insert(1, str(Path(__file__).resolve().parent.parent))
from coeffs5 import TABLE
from functools import reduce
from operator import or_,and_
from collections import Counter
from itertools import combinations
from math import ceil
def subsets(n):
 i=n
 while i:
  yield i
  i=(i-1)&n
def bits(n):
 while n:
  p=n&-n
  n-=p
  yield p
def profiles(private=False):
 for key,V in TABLE.items():
  d,k,j,D,hs,m=key
  if bool(D)!=private:continue
  u=(1<<k)-1;flag=sum(h<<i for i,h in enumerate(hs,k))+(((1<<m)-1)<<(k+j))
  this=D
  yield (d,k,j,flag,this)
  if D and k==2:yield (d,k,j,flag,2)
class Chart:
 def __init__(self,prof):
  d,k,j,S,D=prof
  x=(1<<d)-1
  U=(1<<k)-1
  guard={1<<i:1<<(k+i%j)for i in range(k)}
  target=guard.get(D)
  h=tuple((S>>i)&1 for i in range(k,k+j))
  design=sum(set(guard.values()))
  key=(d,k,j,int(bool(D)),h,(S&~design).bit_count())
  table=TABLE[key]
  pts=list(bits(x))
  alpha={};W={};T={};G={};L={}
  for p in pts:
   short=int(bool(S&p))
   if p&U:
    role=('U',int(p==D),int(bool(S&guard[p])))
    W[p],T[p],G[p],L[p]=(0,0,0,4)if p==D else (2,6,2,4)
   else:
    role=('H',short,int(p==target)) if p&design else ('P',short)
    W[p],T[p],G[p],L[p]=(34,13,8,5)if short else (27,18,9,5)
   alpha[p]=table[role]
  self.prof=prof;self.x=x;self.pts=pts;self.alpha=alpha
  self.W=W;self.T=T;self.G=G;self.L=L;self.U=U;self.S=S;self.D=D
  self.allow=S|sum(u for u,g in guard.items()if g&S)
  self.live=[v for v in range(1,x+1)if all(not g&v or u&v for u,g in guard.items())]
  self.all=sum(1<<y for y in self.live)
  self.axis={p:sum(1<<y for y in range(1,x+1)if y&p) for p in pts}
  self.down=[sum(1<<z for z in subsets(y)) for y in range(x+1)]
  self.allowed=[not y&~self.allow and (y&S).bit_count()<=3 for y in range(x+1)]
  self.sm=sum(alpha.values())*120
  self.excess=[sum(240*alpha[p]for p in bits(y))-self.sm for y in range(x+1)]
  self.nominal={p:(120 if p&U else 780 if p&S else 810)for p in pts}
  self.rates={p:120*W[p]//L[p] for p in pts}
  self.cut={p:30*W[p]+self.nominal[p]//2-self.rates[p] for p in pts}
  self.shift=[480 if self.allowed[y] else 0 for y in range(x+1)]
  self.free={p:60*T[p]*(L[p]-2)+self.rates[p] for p in pts}
  self.mods={p:list(v for v in subsets(x)if v&p and v!=x)for p in pts}
  self.comp=[[(y,1<<(y&~z)) for y in self.live if y&~z and y&z]for z in range(x+1)]
 def credit(self,p,y): return self.nominal[p]+(self.shift[y] if self.S&p else 0)
 def support(self,p,l,u):
  hits=l&~self.axis[p]
  if not hits:return 1
  for w in self.mods[p]:
   if any(hits&self.axis[q]for q in bits(w)):continue
   if all(not (l>>y&1) or u&z for y,z in self.comp[w]):return 2
  return 3
 def marked(self,p,H):
  return any(y&p and y!=p and not H&self.down[y^p]for y in self.live if H>>y&1)
 def exact(self,H):
  L=[y for y in self.live if H>>y&1]
  C={p:self.support(p,H,H)for p in self.pts}
  v={};touch={}
  score=sum(self.excess[y]for y in L)-self.sm
  for p in self.pts:
   locked=not H>>p&1
   seen=H&self.axis[p]
   mm=[y for y in L if y&p and y!=p and not H&self.down[y^p]]
   touch[p]=reduce(or_,mm,0)
   raw=sum(2*self.credit(p,y) for y in mm)
   if not locked:raw+=120*self.T[p]*self.L[p]
   elif seen:raw-=120*self.W[p]
   else:score+=120*self.G[p]
   score-=120*self.T[p]*sum(y==p or bool(H>>(y^p)&1)for y in L if p&y)
   v[p]=raw
  optional=reduce(or_,touch.values(),0)&~sum(p for p in self.pts if touch[p])
  for p in bits(optional):v[p]-=120*self.G[p]
  indiv={p:max(v[p]//C[p],v[p]//(4 if touch[p]or optional&p else self.L[p]))for p in self.pts}
  coarse=score+sum(indiv.values())
  if coarse<=0:return 0,coarse
  best=(coarse,0)
  for p,Z in touch.items():
   if not Z:continue
   high=C[p]
   total=sum(v[q]for q in bits(Z))
   val=score+sum(v for q,v in indiv.items()if not q&Z)+max(total//high,total//4)
   best=min(best,(val,p))
  if best[0]>0:raise AssertionError((self.prof,L,score,C,v,indiv,best))
  return best[1],coarse
 def coarse(self,l,u,mode=0):
  base=-self.sm
  for p in self.pts:
   if l&self.axis[p]:base-=self.rates[p]
   else:base+=120*self.G[p]
   if mode&1 and l>>p&1 and self.support(p,l,u)==3:
    base-=20*self.T[p]*self.L[p]
  best=(-10**8,0)
  for y in self.live:
   if not u>>y&1:continue
   val=self.excess[y];known=l>>y&1
   single=y&(y-1)==0
   if single:val+=self.free[y]
   for p in self.pts:
    if y&p or not known:
     val-=120*self.T[p]*(l>>(y^p)&1)
    if y&p and not single and not l&self.down[y^p]:
     val+=self.credit(p,y)
     if self.down[y]&u==1<<y:val-=self.cut[p]
   if val>0 or known:base+=val
   if not known:
    j=val+2200*y.bit_count() if val>0 else 1
    best=max(best,(j,y))
  return base,best[1]
 def branch(self,mode=0):
  c=Counter()
  def rec(l,u,depth):
   c['nodes']+=1
   c['depth']=max(c['depth'],depth)
   if l&~u or any(not (u&~self.axis[p])for p in self.pts):c['prune']+=1;return 64
   val,y=self.coarse(l,u,0)
   if val<=0:c['cheap']+=1;return 0
   if mode:
    val,y=self.coarse(l,u,mode)
    if val<=0:c['rebate']+=1;return 32
   if not y:
    assert u==l
    p,v=self.exact(l)
    c['strong']+=1
    if p:c['linked']+=1
    return 32*(3+(p.bit_length()-1 if p else len(self.pts)))
   ll=l|1<<y
   for z in self.live:
    if l>>z&1 and z&y:ll|=1<<(z&y)
   a=rec(ll,u,depth+1)
   b=rec(l,u^(1<<y),depth+1)
   n=a.bit_length()
   # Long trees are split structurally by make_free5.py before encoding.
   assert n<262144
   return y|(n<<5)|((a|(b<<n))<<23)
  plan=rec(0,self.all,0)
  return c,plan
if __name__=='__main__':
 import sys
 mode=int(sys.argv[1])if len(sys.argv)>1 else 1
 total=Counter()
 for pr in profiles():
  c,q=Chart(pr).branch(mode);total+=c
  print(pr,c,flush=True)
 print(total)
