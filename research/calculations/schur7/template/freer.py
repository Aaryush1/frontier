from full import *
from rotate import rotated
def base6(m,u):
 if m in (537,539):a=bases[f'6-lower-{m-1}']
 elif m==529:a=[bases['8-lower-5845'][875*i%1751]for i in range(m)]
 return [a[u*i%m]for i in range(m)]
def template(n,m,u,margin,style,anchor,tail=63):
 a=base6(m,u);p=m-margin
 d=[0]+[127]*(n-1)
 for i in range(1,p):
  d[i]= (1<<a[i]) if style==0 or a[i]==a[-i] else 63
  d[n-i]=d[i] if i<=anchor else tail
 if tail==63:
  for i in range(n-2*p+1,2*p):d[i]=64
 return d
def test(N=1780,Ms=(529,539),Us=(1,),margin=0,style=1,anchors=(160,80,0),tail=63,cap=6000):
 start=time.time()
 for M in Ms:
  for u in Us:
   for a in anchors:
    d=template(N,M,u,margin,style,a,tail)
    r=solve(N,d,('fr',N,M,u,margin,style,a,tail),cap)
    print(N,M,u,margin,style,a,tail,r,round(time.time()-start,2),flush=True)
if __name__=='__main__':
 test(Us=(1,2,3),style=1)
 test(Us=(1,2,3),style=0)
