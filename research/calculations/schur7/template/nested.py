from templ import *
def nested(v,p=161,L=43,G=5,dense=0):
 b=low('b')
 c=low('c')
 def col(t):
  i=t*v%p;h=min(i,p-i)
  if h==0:return -1
  if dense==2:
   return b[h]
  if dense==1:
   return b[h] if b[h]==c[h*33%161]==c[-h*33%161] else -1
  if 0<h<=L and b[h]==c[h*33%161]==c[-h*33%161]:return b[h]
  if h>p-2*(L+1):return 4
  return -1
 return [9]+[col(t)for t in range(1,161)]
def run(start,end,margin,cap,span,dense,m0,m1,step,V='all',U=2,sol='cd19'):
 C=Counter();t0=time.time()
 for n in range(start,end+1):
  for m in range(m0,m1+1,step):
   if math.gcd(U,m)>1:continue
   for v in ([v for v in range(1,81) if math.gcd(v,161)==1] if V=='all' else [V]):
    L=nested(v,dense=dense)
    r=solve(n,plan(n,m,U,L,margin,span),(n,m,U,v,margin,span,dense),cap,sol=sol,test=not cap)
    C[r]+=1
   print('n=',n,m,C,'time',round(time.time()-t0,2),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
