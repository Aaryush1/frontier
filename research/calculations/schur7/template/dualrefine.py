from dual import *
V=[v for v in range(2,890)if math.gcd(v,1779)==1]
def revisit(anchors,cap=25000,secs=36):
 t0=time.time()
 for style,v in anchors:
  if time.time()-t0>secs:break
  d=dual(1,v,style)
  r=solve(1780,d,('dual',1,v,style),cap)
  print(style,v,cap,r,round(time.time()-t0,2),flush=True)
if __name__=='__main__':
 revisit([(style,v)for v in V[:48] for style in [1,2,4]])
