from lazyfullsat import *
def dual(u,v,style,order=None):
 x=bases['7-lower-1778']
 z=[0]
 for i in range(1,1780):
  J=[i*u,(i-1)*v]
  if style==1:J+=[(i-1)*u]
  if style==2:J+=[i*v]
  if style==3:J+=[(i-1)*u,i*v]
  if style==4:J+=[(i-1)*u if i<890 else i*v]
  mask=0
  for j in J:
   if j%1779:mask|=1<<x[j%1779]
  if order and i>1:
   mask^=1<<x[((i-1)*v)%1779]
   mask|=1<<order[x[((i-1)*v)%1779]]
   if i<1779:mask|=1<<x[i*u%1779]
  z.append(mask)
 return z
def run(styles,lim=800,steps=100,cap=1000):
 u=1
 V=[v for v in range(2,890)if math.gcd(v,1779)==1]
 C=Counter();t0=time.time()
 for style in styles:
  for j,v in enumerate(V[:lim]):
   d=dual(u,v,style)
   status=solve(1780,d,('dual',u,v,style),cap)
   C[status]+=1
   if (j+1)%steps==0:print(style,j+1,C,round(time.time()-t0,2),flush=True)
  print(style,'done',C,round(time.time()-t0,2),flush=True)
if __name__=='__main__':run([0,1,2,4],steps=48)
