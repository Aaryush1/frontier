from nested import *
def rotated(n,m,u,margin,keep=True):
 a=bases[f'6-lower-{m-1}'];p=n-2*(m-margin)
 z=[0]+[127 if i<=p else 64 for i in range(1,n//2+1)]
 for i in range(1,m-margin):
  t=u*i%m
  z[i]=1<<a[t] if a[t]==a[-t] else 63
 return z
def series(ns,ms,margin,cap):
 C=Counter();start=time.time()
 for n in ns:
  for m in ms:
   for u in range(1,m//2+1):
    if math.gcd(u,m)>1:continue
    z=rotated(n,m,u,margin)
    C[solve(n,z,('rotate',n,m,u,margin),cap)]+=1
  print(n,C,round(time.time()-start,3),flush=True)
if __name__=='__main__':series(range(1780,1811),[537,539],66,5000)
