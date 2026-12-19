"""Independent integer-only verifier for a seven-colour Schur partition.

Input exactly {"colors":[c1,...,cN]}, each ci an integer 0..6. Records
all pair counts, includes equal summands, and reports extension conflicts.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys

def load(path):
    data = Path(path).read_bytes()
    doc = json.loads(data)
    if type(doc) is not dict or set(doc) != {'colors'}:
        raise ValueError("expected object with sole field colors")
    a = doc['colors']
    if type(a) is not list or not(1 <= len(a) <= 5000):
        raise ValueError("expected 1..5000 colors")
    if any(type(t) is not int or not 0 <= t < 7 for t in a):
        raise ValueError("each color must be a JSON integer 0..6")
    return [-1] + a, hashlib.sha256(data).hexdigest()

def check(c, details=20):
    n = len(c)-1
    pairs = equal = collisions = 0
    bad = [0]*7
    sample = []
    vertices = [0]*len(c)
    for z in range(2,n+1):
        for x in range(1,(z//2)+1):
            y = z-x
            pairs += 1
            equal += int(x==y)
            if c[x] == c[y] == c[z]:
                collisions += 1
                bad[c[x]] += 1
                if len(sample) < details:
                    sample.append([x,y,z,c[z]])
                for v in {x,y,z}:
                    vertices[v] += 1
    assert pairs == n*n//4 and equal == n//2
    extension = [0]*7
    for x in range(1,(n+1)//2+1):
        if c[x] == c[n+1-x]:
            extension[c[x]] += 1
    return dict(n=n,valid=not collisions,pairs=pairs,doublings=equal,
                by_color=[c.count(t) for t in range(7)],
                conflicts=collisions,conflicts_by_color=bad,
                examples_xyzc=sample,
                highest_incidence=sorted([[x,w] for x,w in enumerate(vertices) if w],
                    key=lambda t:(-t[1],t[0]))[:details],
                direct_extension_conflicts=extension,
                min_old_recolors_for_one_more=min(extension),
                mismatched_inverse_pairs=[x for x in range(1,(n+2)//2)
                    if c[x]!=c[n+1-x]][:details])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file')
    p.add_argument('--details',type=int,default=15)
    opt=p.parse_args()
    c,digest=load(opt.file)
    result=check(c,opt.details)
    result['sha256']=digest
    print(json.dumps(result,indent=2))
    sys.exit(0 if result['valid'] else 1)
