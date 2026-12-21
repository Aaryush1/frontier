from math import *
from itertools import product
c=.4005; g=lambda p:(12*p-5*p*p)/7
li=.69314719; l2=log(2)
ts=[]
for a,b,h in product(range(15),range(8),range(5)):
  t=2**a * 3**b * 5**h
  if t<6 or t>20000: continue
  L=a*.69314718+b*1.09861228+h*1.60943791
  U=(a*.69314719+b*1.09861229+h*1.60943792)/(t-1)
  if U>.3585:continue
  C=(t-1)*(1-U)*c*.999*(1-(2*U*(1+2*U)/3)/(1-U)**2)
  ts.append((t,L,U,C,a,b,h))
def logup(logx):
    u=int(logx/l2)
    return min((n*li+exp(logx-n*l2)-1,n) for n in [u,u+1])
def cap(d):
 x=c/d;y=1-x
 def loss(z):
  b=exp(-z)
  l,k=logup(z+log(y+x*b))
  return (x-x*b)*(x-1)+(y+x*b)*l,k
 best=0; params=None
 for t,L,U,C,a,b,h in ts:
  need=L*(g(c)-c)-(t-1)*(d-c)
  if need<=0:continue
  top=need/(y*(1-c))+C/(1-c)-log(y)+x
  if top<best:continue
  lo=0;hi=top
  for _ in range(55):
    z=(lo+hi)/2
    s,n=logup(z)
    lc,k=loss(z)
    if (1-c-C/s)*lc<need:lo=z
    else:hi=z
  if lo>best:
   best=lo;params=(a,b,h,t,k,n)
 return best,params
for d in [.4006,.4007,.4008,.4009,.401,.4015,.402,.4025,.403,.4035,.404,.40421,.40425,.4045,.405,.4055,.406,.4065,.407,.4075,.408,.4085,.409,.4095,.41,.4105,.411,.4115,.412,.4125,.413,.4135,.414,.4145,.415,.4155,.416,.4165,.417,.4175,.418,.4185,.419,.4195,.42,.421,.422,.423,.424,.425,.426,.427,.428,.429,.43,.431,.432,.433,.434,.435,.436,.437,.438,.439,.44,.445,.45]:
 z,opt=cap(d)
 if opt is None: continue
 p=max(0,int(z/log(10))-1)
 base=floor(exp(z-p*log(10)))
 z=log(base)+p*log(10)
 x=c/d
 _,k=logup(z+log(1-x+x*exp(-z)))
 _,n=logup(z)
 print(d,'params',*opt[:4],k,n,base,p)
