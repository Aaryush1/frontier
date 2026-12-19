"""Nonreflective Schur SAT repair, seeded domains constrained by single-change costs or fixed fragments."""
from sym import *
def grades(seed):
 n=len(seed)-1
 E=[[0]*7 for i in range(n+1)]
 for i in range(1,n+1):
    v=seed[i]
    if 2*i<=n:E[i][seed[2*i]]+=1
    for j in range(i,n+1):
        if seed[j]!=v:continue
        if i+j<=n:E[i+j][v]+=1
        if j>i and j!=2*i:E[j-i][v]+=1
 return E
def reduce_dom(dom):
 n=len(dom)-1
 mask=(1<<(n+1))-2
 at=[0]*7
 ban=[0]*7
 for i,row in enumerate(dom):
    if not i:continue
    for c in range(7):
        if c not in row:ban[c]|=1<<i
 while True:
    exc=mask
    for b in ban:exc&=b
    if exc:return None
    upd=False
    for c in range(7):
        unique=mask&~(at[c]|ban[c])
        for b in range(7):
            if b!=c:unique&=ban[b]
        if not unique:continue
        upd=True
        at[c]|=unique
        for j in bits(unique):
            ban[c]|=(at[c]<<j)|(at[c]>>j)
            if j%2==0:ban[c]|=1<<(j//2)
        if at[c]&ban[c]:return None
    if not upd:break
 return [[]]+[[c for c in range(7)if not ban[c]>>i&1] for i in range(1,n+1)]
def attempt(dom,seed,lim=3000,solver='cadical195',tag=''):
 t=time.monotonic()
 d=reduce_dom(dom)
 if not d:
    print(tag,'unsat(up)',flush=True)
    return False
 n=len(d)-1
 ids=[[0]*7 for i in d];cnt=0
 with Solver(name=solver) as s:
    bias=[]
    for i,row in enumerate(d):
        if not i:continue
        lits=[]
        for c in row:
            cnt+=1;ids[i][c]=cnt;lits.append(cnt);bias.append(cnt if c==seed[i] else -cnt)
        s.add_clause(lits)
        for a,b in combinations(lits,2):s.add_clause([-a,-b])
    # Generate clauses by color. Nonincident, already impossible triples omitted.
    for c in range(7):
        xs=[i for i in range(1,n+1) if ids[i][c]]
        for k,i in enumerate(xs):
            for j in xs[k:]:
                if i+j>n:break
                if ids[i+j][c]:
                    s.add_clause([-ids[i][c],-ids[j][c],-ids[i+j][c]])
    s.set_phases(bias);s.conf_budget(lim)
    print(tag,'var',s.nof_vars(),'clauses',s.nof_clauses(),end=' ',flush=True)
    ans=s.solve_limited()
    print('SAT',ans,'conf',s.accum_stats()['conflicts'],'time',round(time.monotonic()-t,2),flush=True)
    if ans:
        model=set(s.get_model())
        r=[-1]+[next(c for c in d[i]if ids[i][c]in model)for i in range(1,n+1)]
        assert not conflicts(r)
        emit(n+1,r);raise SystemExit
    return ans
def tdomain(seed,E,t,m=537):
 P=len(seed)
 return [[]]+[[c for c in range(7)if (c==seed[i] or row[c]<=t) and (c!=6 or m<=i<=P-m) and (c==6 or min(i,P-i)<=P-2*m)] for i,row in enumerate(E[1:],1)]
if __name__=='__main__':
 for p in range(1780,1787):
    seed=read(f'pal{p}.json')[:1780]
    e=grades(seed)
    for t in [8,10,12,14,16,18,20,22,24,27]:
        if attempt(tdomain(seed,e,t),seed,tag=f'p={p} t={t}')==None:break
