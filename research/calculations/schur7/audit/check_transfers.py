from cyclic import *
from time import monotonic
def run(mode,limit,choices):
 t=monotonic(); verdict=Counter()
 for k in choices:
    if gcd(k,m)!=1:continue
    D=propagate(m,phase(m,k,[i*k for i in mode]))
    if D is None:verdict['propagation']+=1;continue
    val,d=sat(m,D,'cadical195',limit)
    print(k,val,d['conflicts'],round(monotonic()-t,2),flush=True)
    verdict[str(val)]+=1
    if val:break
 print('mode',mode,'verdicts',verdict,'time',round(monotonic()-t,2),flush=True)
if __name__=='__main__':
 run([-1,0],200000,range(1,m))
 if not Path('transfer-witness.json').exists():
    run([-1,0,1],15000,[1,2,4,5,8,10,11,19,29,37,41,43,71,87,91,99,119,537,535,536,538,592])
