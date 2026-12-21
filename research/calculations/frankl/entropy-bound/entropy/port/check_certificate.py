"""Independent exact arithmetic checks for the new certificate.

Recomputes integer pair checks and linear corner residuals from the generated
Lean sources. This is a diagnostic. Only the full Lean library establishes
the supporting analytic estimates and validates the enclosure inputs.
The integer formulas and original witnesses follow Luke Ivers, Frankl4002,
Apache 2.0, especially YZCertCheck.lean and RationalLogCert.lean.
"""
from math import prod
if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")
from ast import literal_eval
from fractions import Fraction
from pathlib import Path
import re
base=Path(__file__).resolve().parent
src=base/'adapted'
data=(src/'YZCertificateData.lean').read_text()
def lst(s,name):
    z=s.split('def '+name+' :',1)[1].split(':= ',1)[1].split('\n]',1)[0]+']'
    return literal_eval(z.replace('⟨','(').replace('⟩',')'))
def band(k,target=4005):
    prefix='band%02d'%k
    vals=data.split('def '+prefix+' : BandSpec where',1)[1].split('theorem',1)[0]
    M,m,D,l,L,h,H,n,r=[int(re.search(r'\b'+name+r' := (\d+)', vals).group(1)) for name in ('M','mNum','mDen','loNum','loDen','hiNum','hiDen','n','recCount')]
    nodes,cols,records,rows=[lst(data,prefix+name) for name in ('Nodes','Cols','Recs','IdxRows')]
    assert m==10000-target and D==10000
    assert len(cols)==n+1 and all(min(row)>=0 and 2*row[1]<=5*M for row in cols)
    assert nodes[0]==0 and nodes[-1]==M and all(a<b for a,b in zip(nodes,nodes[1:]))
    assert all(0<s<M and 0<a<M and 2*u<=s and u<=2*(M-s) for s,a,u,*_ in records)
    assert all(len(row)==n-i and 0<=min(row) and max(row)<r for i,row in enumerate(rows))
    corners=(src/('YZCorners%02d.lean'%k)).read_text()
    z,lg=lst(corners,'zLoList'),lst(corners,'recLogsList')
    U=int(re.search('checkAllNodeEnts '+prefix+' (\\d+)',corners).group(1))
    assert n==len(rows) and r==len(records)==len(lg)
    assert len(z)==n+1==len(cols)==len(nodes)
    def margin(a,b,rid):
        x,y=nodes[a],nodes[b]
        A,B,C=cols[a]; R,S,T=cols[b]
        g=records[rid][3]; l0,l1,l2=lg[rid]
        entropy=((5*M-2*S+2*T)*z[a]+(5*M-2*B+2*C)*z[b])*M**2*D*L*H
        gp=2*(M**2-x*y)*g*U*D*L*H
        lp=-12*(y*(M-x)*l0+x*(M-y)*l1+(M-x)*(M-y)*l2)*M*D*L*H
        kp=-2*((x*D-m*M)*R+(y*D-m*M)*A)*M*U*L*H
        low=2*l*(S+B)*M**2*U*D*H
        high=-2*h*(T+C)*M**2*U*D*L
        score=entropy+gp+lp+kp+low+high
        assert score>0,(k,a,b,score)
        sensitivity=2*M**2*U*L*H*D*(A+R)
        return Fraction(score,sensitivity) if sensitivity else Fraction(1)
    ws=read_ws(k); assert len(ws)==r*(r+1)//2
    for w,(i,j) in zip(ws,((i,j) for i in range(r) for j in range(i,r))):
        coeff(records[i],records[j],w,M)
    minimum = min((margin(i+u,j+v,rid),i,j,u,v,rid) for i,row in enumerate(rows)
        for j,rid in enumerate(row,start=i) for u in range(2) for v in range(2))
    return minimum, len(ws), 2*n*(n+1), Fraction(l,L), Fraction(h,H)
def unpack(w):
    return (w%2**40) * 2**((w>>40)%256)
def read_ws(k):
    raw=(src/('YZPairs%02d.lean'%k)).read_text()
    if 'public import YZPairs%02dBlock'%k in raw:
        raw=(src/('YZPairs%02dBlock.lean'%k)).read_text()+raw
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
    return None

if __name__=="__main__":
    assert (src/"YZCertCheck.lean").read_bytes()==(base/"upstream/YZCertCheck.lean").read_bytes()
    pairs=corners=0
    end=Fraction(1,5000)
    for i in range(1,13):
        minimum,p,c,lo,hi=band(i)
        assert lo==end and lo<hi
        end=hi
        pairs+=p
        corners+=c
        print("Band %2d  pairs %5d  corners %5d  all positive"%(i,p,c))
    assert pairs==70626 and end==Fraction(7,10)
    print(f"PASS at 4005/10000. Total packed pairs {pairs}. Total corners {corners}.")
