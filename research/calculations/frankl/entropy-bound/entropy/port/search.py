"""Reconstruct the 0.4005 numerical witness for inspection.

Uses the fixed grid, records, assignments, packed pair witnesses and log
lower bounds in Luke Ivers' Apache-2.0 Frankl4002. See NOTICE and README.md.
The search is optional, and floating-point margins are not proofs.
"""
from ast import literal_eval
from dataclasses import dataclass
from functools import lru_cache
from math import log, prod
from pathlib import Path
import sys, re, json, warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack
from scipy.special import xlogy

src=Path(__file__).parent/'upstream'
data=(src/'YZCertificateData.lean').read_text()
def lst(s,name):
    z=s.split('def '+name+' :',1)[1].split(':= ',1)[1].split('\n]',1)[0]+']'
    return literal_eval(z.replace('⟨','(').replace('⟩',')'))

def rows_for(k):
    prefix='band%02d'%k
    vals=data.split('def '+prefix+' : BandSpec where',1)[1].split('theorem',1)[0]
    M,m,D,l,L,h,H,n,r=[int(re.search(r'\b'+name+r' := (\d+)', vals).group(1)) for name in ('M','mNum','mDen','loNum','loDen','hiNum','hiDen','n','recCount')]
    nodes,cols,records,rows=[lst(data,prefix+name) for name in ('Nodes','Cols','Recs','IdxRows')]
    corners=(src/('YZCorners%02d.lean'%k)).read_text()
    z,lg=lst(corners,'zLoList'),lst(corners,'recLogsList')
    U=int(re.search('checkAllNodeEnts '+prefix+' (\\d+)',corners).group(1))
    # Half-space with tightest constant for each identical pair of nodes.
    pairs={}
    for i,row in enumerate(rows):
      for j,rid in enumerate(row,start=i):
       for u in range(2):
        for v in range(2):
         a=i+u;b=j+v
         x,y=nodes[a]/M,nodes[b]/M
         c=2.5*((z[a]+z[b])/U)+(1-x*y)*(records[rid][3]/M)-6*(y*(1-x)*lg[rid][0]+x*(1-y)*lg[rid][1]+(1-x)*(1-y)*lg[rid][2])/U
         pair=(min(a,b),max(a,b))
         pairs[pair]=min(c,pairs.get(pair,float('inf')))
    return M,np.array(nodes)/M,np.array(z)/U,l/L,h/H,pairs
def columns(k,target):
    M,x,H,l,h,pairs=rows_for(k)
    m=1-target
    ii=[];jj=[];vv=[];rhs=[]
    n=len(x)
    for i,((a,b),C) in enumerate(pairs.items()):
        for u,v in ((a,b),(b,a)):
            ii.extend([i]*3); jj.extend([u*3,u*3+1,u*3+2])
            vv.extend([x[v]-m,H[v]-l,h-H[v]])
        ii.append(i);jj.append(3*n);vv.append(1)
        rhs.append(C)
    A=coo_matrix((vv,(ii,jj)),shape=(len(pairs),3*n+1)).tocsc()
    opts={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,
       'threads':1, 'parallel':False}
    import warnings
    with warnings.catch_warnings():
      warnings.simplefilter('ignore')
      r=linprog([0]*(3*n)+[-1],A_ub=A,b_ub=rhs,bounds=[(0,None),(0,2.5),(0,None)]*n+[(None,None)],method='highs-ds',options=opts)
    if not r.success: print(k,'fail',r.message,flush=True);return None
    print(k,r.x[-1],flush=True)
    if r.x[-1]<=1e-10:return None
    return [[max(0,round(v*M)) for v in row] for row in r.x[:-1].reshape(n,3)]

@dataclass
class Grid:
 k:int
 x:np.ndarray
 lo:float
 hi:float
 rec:np.ndarray
 ids:np.ndarray
 scale:int=10**16
 @classmethod
 def base(cls,k):
    M,x,H,l,h,pairs=rows_for(k)
    prefix='band%02d'%k
    records,rows=[lst(data,prefix+name) for name in ('Recs','IdxRows')]
    corners=(src/('YZCorners%02d.lean'%k)).read_text()
    lg=lst(corners,'recLogsList')
    U=int(re.search('checkAllNodeEnts '+prefix+' (\\d+)',corners).group(1))
    rec=np.column_stack((np.array(records,dtype=float)[:,3]/M,-6*np.array(lg,dtype=float)/U))
    ids=np.array([r for row in rows for r in row])
    return cls(k,x,l,h,rec,ids,M)
 def __post_init__(self):
    x=self.x; n=len(x)
    self.H=-xlogy(x,x)-xlogy(1-x,1-x)
    self.H=np.maximum(self.H-2e-12,0)
    i,j=np.triu_indices(n-1)
    self.a=np.stack([i,i,i+1,i+1],axis=1)
    self.b=np.stack([j,j+1,j,j+1],axis=1)
    self.mapt=np.minimum(self.a,self.b)*n+np.maximum(self.a,self.b)
    self.ii,self.jj=np.triu_indices(n)
    a,b=x[self.a],x[self.b]
    q=np.stack([1-a*b,b*(1-a),a*(1-b),(1-a)*(1-b)],axis=-1)
    self.constant=q@self.rec.T+2.5*(self.H[self.a]+self.H[self.b])[...,None]
 def dual(self,c):
    x,H=self.x,self.H
    m=1-c; l,h=self.lo,self.hi
    q=np.stack([m-x,l-H,H-h],axis=1)
    a,b=self.ii,self.jj
    rc=np.column_stack((-q[b],-q[a],np.ones(len(a))))
    n=len(x)
    ic=np.column_stack((a*3,a*3+1,a*3+2,b*3,b*3+1,b*3+2,np.full(len(a),3*n)))
    A=coo_matrix((rc.ravel(),(np.repeat(np.arange(len(a)),7),ic.ravel())),shape=(len(a),3*n+1)).tocsc()
    rhs=np.full(n*n,1e12)
    chosen=np.take_along_axis(self.constant,self.ids[:,None,None],axis=2)
    np.minimum.at(rhs,self.mapt,chosen[...,0])
    opts={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,'threads':1,'parallel':False}
    import warnings
    with warnings.catch_warnings():
      warnings.simplefilter('ignore')
      r=linprog([0]*(3*n)+[-1],A_ub=A,b_ub=rhs[a*n+b],bounds=[(0,None),(0,2.5),(0,None)]*n+[(None,None)],method='highs-ds',options=opts)
    if not r.success: raise ValueError(r.message)
    self.cols=r.x[:-1].reshape(n,3)
    d=self.cols@q.T
    self.margin=self.constant+d[self.a,self.b][...,None]+d[self.b,self.a][...,None]
    self.margin=self.margin.min(axis=1)
    self.score=r.x[-1]
    return self.score

def unpack(w):
    return (w%2**40) * 2**((w>>40)%256)
def read_ws(k):
    raw=(src/('YZPairs%02d.lean'%k)).read_text()
    return [int(n) for m in re.finditer(r'private def r\d+_b\d+_ws : List ℕ := \[(.*?)\]',raw,re.S) for n in re.findall(r'\d+',m.group(1))]
def coeff(r,s,w,M=10**16):
    m=r[0]*s[0]+r[2]*s[2]
    assert m<M*M
    a,b=r[1],s[1]
    p=[m*a*b,m*a*(M-b),m*(M-a)*b,m*(M-a)*(M-b),(M*M-m)*M*M]
    *xs,J=[unpack(w>>(48*i)) for i in range(5)]
    R=J**4;D=prod(J+x for x in xs)-R
    Q=[x*J**3 for x in xs]; H=prod(D-z for z in Q)
    assert sum(Q)<D and min(p)>0 and min(xs)>0 and J>0
    S=10**36; U=(D+R)*M**12*S
    emax=min([U*z**3*(D-z)//(p[i]**3*H*(R+z)) for i,z in enumerate(Q)]+[U*(D-sum(Q))**3//(p[4]**3*H)])
    c=(r[3]+s[3])*(M//2)+sum(a*b for a,b in zip(r[4:],s[4:]))
    n=M*M*2**44; z=n-max(c,0); assert z>0
    E=(S*n+z-1)//z
    for _ in range(44):E=(E**2+S-1)//S
    assert E<=emax,(E,emax)
    return log(emax/S)-c/(M*M)
@lru_cache(None)
def loadpair(k):
    r=lst(data,'band%02dRecs'%k)
    ids=read_ws(k); n=len(r)
    assert len(ids)==n*(n+1)//2,(len(ids),n)
    gaps=np.zeros((n,n))
    for z,(i,j) in enumerate(zip(*np.triu_indices(n))):
        gaps[i,j]=gaps[j,i]=coeff(r[i],r[j],ids[z])
    return gaps,np.asarray(r,dtype=float)/1e16

def prices(k,c,grid=None):
    gaps,rec=loadpair(k)
    if grid is None:grid=Grid.base(k)
    x=grid.x;H=grid.H;l=grid.lo;h=grid.hi;m=1-c;n=len(x);r=len(rec)
    q=np.stack([m-x,l-H,H-h],axis=1)
    a=grid.a.ravel();b=grid.b.ravel(); ids=np.repeat(grid.ids,4)
    rhs=np.take_along_axis(grid.constant,grid.ids[:,None,None],axis=2).ravel()
    rc=np.column_stack((-q[b],-q[a],x[a]*x[b]-1,np.ones(len(a))))
    ic=np.column_stack((a*3,a*3+1,a*3+2,b*3,b*3+1,b*3+2,3*n+ids,np.full(len(a),3*n+r)))
    A=coo_matrix((rc.ravel(),(np.repeat(np.arange(len(a)),8),ic.ravel())),shape=(len(a),3*n+r+1)).tocsc()
    i,j=np.triu_indices(r);ng=len(i)
    B=coo_matrix((np.full(2*ng,.5),(np.tile(np.arange(ng),2),3*n+np.r_[i,j])),shape=(ng,3*n+r+1)).tocsc()
    opts={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,'threads':1,'parallel':False}
    with warnings.catch_warnings():
      warnings.simplefilter('ignore')
      sol=linprog([0]*(3*n+r)+[-1],A_ub=vstack((A,B)),b_ub=np.r_[rhs,gaps[i,j]-1e-9],bounds=[(0,None),(0,2.5),(0,None)]*n+[(None,None)]*(1+r),method='highs-ds',options=opts)
    if not sol.success:print(sol.message);return None
    return sol.x[-1],sol.x[3*n:3*n+r],sol.x[:3*n].reshape(n,3)

def setup(k,c,grid=None):
    gaps,rec=loadpair(k)
    if grid is None:grid=Grid.base(k)
    x=grid.x;H=grid.H;l=grid.lo;h=grid.hi;m=1-c;n=len(x);r=len(rec)
    q=np.stack([m-x,l-H,H-h],axis=1)
    a=grid.a.ravel();b=grid.b.ravel(); ids=np.repeat(grid.ids,4)
    rhs=np.take_along_axis(grid.constant,grid.ids[:,None,None],axis=2).ravel()
    rc=np.column_stack((-q[b],-q[a],x[a]*x[b]-1,np.ones(len(a))))
    ic=np.column_stack((a*3,a*3+1,a*3+2,b*3,b*3+1,b*3+2,3*n+ids,np.full(len(a),3*n+4*r)))
    A=coo_matrix((rc.ravel(),(np.repeat(np.arange(len(a)),8),ic.ravel())),shape=(len(a),3*n+4*r+1)).tocsc()
    i,j=np.triu_indices(r);ng=len(i)
    caps=gaps+rec[:,4:]@rec[:,4:].T
    ci=np.column_stack((3*n+i,3*n+j,3*n+r+3*i,3*n+r+3*i+1,3*n+r+3*i+2,3*n+r+3*j,3*n+r+3*j+1,3*n+r+3*j+2))
    opts={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'threads':1,'parallel':False}
    def grad(v,delta):
      pv=v@v.T; slack=caps-pv
      cv=np.column_stack((np.full((ng,2),.5),v[j],v[i]))
      B=coo_matrix((cv.ravel(),(np.repeat(np.arange(ng),8),ci.ravel())),shape=(ng,3*n+4*r+1)).tocsc()
      with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        sol=linprog([0]*(3*n+4*r)+[-1],A_ub=vstack((A,B)),b_ub=np.r_[rhs,slack[i,j]-1e-8],bounds=[(0,None),(0,2.5),(0,None)]*n+[(None,None)]*r+[(-delta,delta)]*(3*r)+[(None,None)],method='highs-ds',options=opts)
      if not sol.success:raise ValueError(sol.message)
      return sol.x[-1],sol.x[3*n:3*n+r],sol.x[:3*n].reshape(n,3),sol.x[3*n+r:-1].reshape(r,3)
    return rec,grad

def improve(k,target=.4005,steps=40):
    rec,grad=setup(k,target);v=rec[:,4:].copy()
    if np.max(abs(v))<1e-8:
       v=np.random.default_rng(11459).normal(0,.003,size=v.shape)
    value,dg,cols,_=grad(v,0); step=.007
    print(k,'initial',value,flush=True)
    for i in range(steps):
       if value>1e-7:break
       linear,*_,dv=grad(v,step)
       new,dg1,cols1,_=grad(v+dv,0)
       if new>value:
          v+=dv;value=new;dg=dg1;cols=cols1
          if new>linear-1e-6:step*=1.3
       else:step*=.4
       if step<1e-6:break
    print('end',k,value,flush=True)
    if value>0:
      M=10**16
      raw=lst(data,'band%02dRecs'%k)
      rec1=[tuple(rr[:3])+(rr[3]+round(d*M),)+tuple(round(x*M) for x in row) for rr,d,row in zip(raw,dg,v)]
      return rec1,[[max(0,round(x*M)) for x in row] for row in cols]
    raise ValueError(f"LP did not find a positive margin in band {k}")

def generate():
    result={}
    M=10**16
    for k in range(1,13):
        orig=lst(data,'band%02dRecs'%k)
        if k in (1,10,11):
            rows,cols=improve(k)
        elif k==12:
            g=Grid.base(k)
            g.lo=.557
            margin,dg,c=prices(k,.4005,g)
            assert margin>0
            rows=[list(r) for r in orig]
            for r,delta in zip(rows,dg): r[3]+=round(delta*M)
            cols=[[max(0,round(x*M)) for x in row] for row in c]
        else:
            rows=orig
            cols=columns(k,.4005)
        if k==11:
            g=Grid.base(k)
            g.hi=.557
            dg=np.array(rows,dtype=float)[:,3]/1e16-g.rec[:,0]
            g.constant+=(1-g.x[g.a]*g.x[g.b])[...,None]*dg
            margin=g.dual(.4005)
            assert margin>0
            cols=[[max(0,round(x*M)) for x in row] for row in g.cols]
        assert cols and len(rows)==len(orig) and all(u[:3]==tuple(v[:3]) for u,v in zip(orig,rows))
        prices_changed={str(i):v[3:] for i,(u,v) in enumerate(zip(orig,rows)) if u!=tuple(v)}
        result[str(k)]={'columns':cols,'prices':prices_changed}
    return result

if __name__=='__main__':
    generated=json.dumps(generate(),separators=(',',':'))
    expected=(src.parent/'certificate-4005.json').read_text()
    (src.parent/'candidate.json').write_text(generated)
    if generated.strip()!=expected.strip():
        raise SystemExit('Floating search found a different candidate. Use the fixed certificate for replay.')
    print('Reproduced the fixed witness in candidate.json.')
