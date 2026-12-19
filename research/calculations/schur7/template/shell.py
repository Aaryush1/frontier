from nested import *
def shell(k):
 if k=='s':
  return bases['8-lower-5845'][:149]
 if k=='m':
  return bases['6-lower-538'][:145]
 if k=='a':
  return low('c')
 if k=='e':
  return low('b')
def series(ns,ms,ks,margin=0,cap=5000,prop=False,start=1,step=1):
 starttime=time.time()
 C=Counter(); live=[]
 for n in ns:
  for k in ks:
   L=shell(k)
   for m in ms:
    for u in range(start,m//2+1,step):
     if math.gcd(u,m)>1:continue
     z=plan(n,m,u,L,margin,len(L)-1)
     r=solve(n,z,('shell',n,m,u,k,margin),cap,test=prop)
     if r=='open':live.append((n,m,u,k))
     C[r]+=1
   print('n=',n,k,C,'time',round(time.time()-starttime,2),flush=True)
 return live
if __name__=='__main__':
 series([1780,1781,1783],[529,535,537,539,541,543,545],['s','m','a','e'])
