from nested import *
def run4(Ns,Ms,ps,vs,us,L=43,span=158,margin=10,cap=5000):
 C=Counter();start=time.time()
 for n in Ns:
  for m in Ms:
   for u in us:
    if math.gcd(u,m)>1:continue
    for p in ps:
     for v in vs:
      if math.gcd(v,p)>1:continue
      lo=nested(v,p,L=L)
      z=plan(n,m,u,lo,margin,span)
      C[solve(n,z,('grid',n,m,u,p,v,L,span,margin),cap)]+=1
  print(n,C,round(time.time()-start,2),flush=True)
if __name__=='__main__':
 run4(range(1780,1788),range(535,546,2),[159,160,161,162,163],[38,39,40],[2],L=43,span=145,margin=16)
