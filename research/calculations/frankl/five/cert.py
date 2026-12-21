"""Construct the binary branching certificates. All arithmetic is rechecked in Lean."""
from verify import ALPHA,atoms
from collections import Counter
def setup(typ):
 d,k,j=typ
 X=(1<<d)-1;U=(1<<k)-1;G=((1<<j)-1)<<k
 H={p:1<<(k+i%j) for i,p in enumerate(atoms(U))}
 coeff=ALPHA[typ]
 alpha=lambda p: coeff[1 if p&U else 2 if p&G else 0]
 all=[y for y in range(1,X+1)if not any(y&g and not y&u for u,g in H.items())]
 return X,U,G,H,alpha,all
def rootless(typ,tracking=False,verbose=True,prune=False,order=1):
 X,U,G,H,alpha,all=setup(typ)
 P=X^U
 bit=lambda y:1<<y
 among=lambda F,y:F>>y&1
 labels=[0,*all]
 full=sum(map(bit,all))
 sm=sum(map(alpha,atoms(X)))
 allowed=[[]for _ in range(X+1)]
 vis=[sum(bit(y)for y in all if p&y)for p in atoms(X)]
 no=[full-v for v in vis]
 charge=[sum(540 if p&U else 510 for p in atoms(y))for y in range(X+1)]
 credit=[sum(360 if p&U else 170 for p in atoms(y))for y in range(X+1)]
 reserve=510
 adj=[]
 subsets=[]
 contrib=[0]*(X+1)
 vischarge=[360 if p&U else 510 for p in atoms(X)]
 cand=lambda y:sum(2*alpha(p)for p in atoms(y))-sm
 for y in range(X+1):
  k=y.bit_count()
  contrib[y]=cand(y) + ((2070 if y&P else 360) if k==1 else 0)
  adj.append(sum(bit(y^p)for p in atoms(P)if y^p))
  subsets.append(sum(bit(z)for z in all if z&y==z and z!=y))
  allowed[y]=[z for z in all if z&y==z and z!=y]
 count=Counter();ex=0;records=[]
 def rec(L,U0,depth):
  nonlocal ex
  count['nodes']+=1
  count['depth']=max(count['depth'],depth)
  if L&~U0:return 0
  if L and any(not (U0&q)for q in no):return 0
  if prune and L:
   for x in all:
    if among(U0,x) and not among(L,x) and any(x&y and not among(U0,x&y)for y in all if among(L,y)):
     U0^=bit(x)
  cost=-sm
  for pm,v,w in zip(atoms(X),vis,vischarge):
   if L&v:cost-=w
  best=(-1,0);opt=0
  for y in all:
   if not among(U0,y):continue
   known=among(L,y)
   v=contrib[y]
   v-=1560*(adj[y]&L&((bit(y)-1) if known else full)).bit_count()
   if y.bit_count()>=2:
    Q=y
    for z in allowed[y]:
     if among(L,z):Q&=z
    if Q==y:
     allow=credit[y] if not subsets[y]&U0 else charge[y]
    else:allow=charge[Q]
    v+=allow
   if known or v>0:cost+=v
   if not known:
    nn=abs(v)//4
    if v>0:
     if order==0:val=v
     elif order==1:val=v+500*y.bit_count()
     elif order==2:val=v+300*(adj[y]&U0).bit_count()
     elif order==3:val=v+500*(adj[y]&U0).bit_count()+500*y.bit_count()
     else:val=3000*y.bit_count()+v
    else:val=1
    best=max(best,(val,y))
  if cost<=0:return 0
  if best[0]<0:
   assert cost<=510 and any(among(L,p) and any(among(L,y) and y&p and y&P!=p and not any(among(U0,z) and not z&p for z in allowed[y])for y in all)for p in atoms(P))
   count['failure']+=1;ex=max(ex,cost)
   records.append((cost,[y for y in all if among(L,y)]));return 0
  x=best[1]
  count['branches']+=1
  if tracking:count[x]+=1
  L1=L|bit(x)
  for y in all:
   if among(L,y) and x&y:L1|=bit(x&y)
  a=rec(L1,U0,depth+1)
  b=rec(L,U0^bit(x),depth+1)
  i=a.bit_length();assert i<262144
  return x|(i<<5)|((a|(b<<i))<<23)
 code=rec(0,full,0)
 if verbose:print(typ,count,'exceptions',ex,records[:3],flush=True)
 return code
