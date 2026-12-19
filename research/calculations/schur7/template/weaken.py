from nested import *
def run(n,m,u,v,p,L,span,margin,free=(),cap=10000,sol='cd19'):
 lo=nested(v,p,L=L)
 lo=[x if x not in free else -1 for x in lo]
 z=plan(n,m,u,lo,margin,span)
 t0=time.time()
 status=solve(n,z,('weaken',n,m,u,v,p,L,span,margin,free),cap,sol=sol)
 print(n,m,u,v,p,L,span,margin,free,status,round(time.time()-t0,3),flush=True)
if __name__=='__main__':
 for margin in [0,26]:
  for span in [160,142,118,102,90,80,72]:
   run(1780,537,2,39,161,43,span,margin,cap=15000)
  for L in [40,36,34,32,30,26,22]:
   run(1780,537,2,39,161,L,156,margin,cap=15000)
  for f in [(0,),(1,),(2,),(3,),(4,),(1,3),(2,4),(0,2),(2,3),(0,3),(0,1),(0,4),(1,2),(1,4),(3,4)]:
   run(1780,537,2,39,161,43,156,margin,free=f,cap=15000)
