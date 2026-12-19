import numpy as np,itertools as it, json
from scipy.optimize import milp, Bounds, LinearConstraint
def act(i):return i if i==12 else i//3*3+(i+1)%3
def orbit(t):
    return sorted(set(frozenset([i if i==12 else i//3*3+(i+s)%3 for i in t]) for s in range(3)),key=lambda b:sorted(b))
def reps(k):
    for t in it.combinations(range(13),k):
        o=orbit(t)
        if o[0]==set(t):yield o
B=sorted(reps(7),key=len)
A=[];l=[]
for k,lb in [(1,14),(2,6),(3,3),(4,1)]:
 for o in reps(k):
    A.append([sum(o[0]<=b for b in z) for z in B]);l.append(lb)
for f in [[0,1,2,3,4],[0,5],[0,1]]:
 print('fixed:',[sorted(B[i][0]) for i in f],flush=True)
 x=np.array([int(i in f) for i in range(6)])
 D=np.array(A);lb=l-D[:,:6]@x
 M=np.vstack([D[:,6:],np.ones((1,570))]);n=(29-len(f))//3
 r=milp(np.zeros(570),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(M,np.r_[lb,n],np.r_[np.full(len(l),np.inf),n]),options={'time_limit':10})
 print(r.message,flush=True)
 if r.x is not None:
    blocks=[sorted(i+1 for i in b) for j,val in enumerate(np.r_[x,r.x]) if val>.5 for b in B[j]]
    assert len(blocks)==29 and len(set(t for b in blocks for t in it.combinations(b,4)))==715
    json.dump(dict(blocks=blocks),open('witness.json','w'))
    break
