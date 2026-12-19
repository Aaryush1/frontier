from freer import *
def run(n=1780,alpha=36,style=1,margin=0,cap=15000):
 C=Counter();start=time.time()
 for M in [529,537,539]:
  for u in range(1+(M==537),M//2+1):
   if math.gcd(u,M)>1:continue
   d=template(n,M,u,margin,style,alpha,63)
   C[solve(n,d,('asym',n,M,u,margin,style,alpha),cap)]+=1
   if u%40==0: print(n,M,u,C,round(time.time()-start,1),flush=True)
  print(n,M,'done',C,round(time.time()-start,1),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
