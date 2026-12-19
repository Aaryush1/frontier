from dom import *
lib=c.CDLL('./domlazy.so')
W=(c.c_uint8*(N+1))()
def add(q,s):
 cnf=buf[:s]; j=0
 while j<s:
  t=cnf.index(0,j);q.add_clause(cnf[j:t]);j=t+1
def trial(P,k,cap,budget=3500,verbose=False,solver='cd19'):
 t=time.monotonic();a=seed(P)
 lib.init(a,P,k)
 s=lib.prepare(cap,D,buf,phase)
 if s<0:return 'prop',0,0,0,0.0
 with Solver(name=solver) as q:
  add(q,s)
  q.set_phases(phase[1:])
  for n in range(100):
   j=q.accum_stats()['conflicts']
   if j>=budget:return 'timeout',n,s,j,round(time.monotonic()-t,3)
   q.conf_budget(budget-j)
   r=q.solve_limited()
   if not r:return 'unsat' if r==False else 'timeout',n,s,q.accum_stats()['conflicts'],round(time.monotonic()-t,3)
   M=set(q.get_model())
   W[1:]=[next(c for c in range(7)if D[i]>>c&1 and 7*i+c in M)for i in range(1,N+1)]
   b=lib.refine(D,W,buf)
   if not b:
    w=W[1:]
    for i in range(N):
     for j in range(i,N-1-i):
      assert w[i]!=w[j] or w[i]!=w[i+j+1]
    print('FOUND',P,k,cap,flush=True)
    json.dump({'colors':w},open('winner.json','w'));sys.exit(0)
   if verbose:print('step',n,q.accum_stats()['conflicts'],b,flush=True)
   add(q,b);s+=b
  return 'incomplete',n,s,q.accum_stats()['conflicts'],round(time.monotonic()-t,3)
if __name__=='__main__':
 for p,k in [(1780,1),(1785,179),(1783,623),(1785,416),(1785,832),(1781,1),(1787,1),(1783,179),(1788,25),(1844,1)]:
  for cap in [30,35,40,45,50,55,60]:
   r=trial(p,k,cap,3000)
   print(p,k,cap,*r,flush=True)
   if r[0]=='timeout':break
