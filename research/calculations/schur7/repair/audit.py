"""Independent ordinary-interval recount of the retained near colorings."""
from pathlib import Path
from inspectbase import read
import json,hashlib

def audit(a):
 n=len(a)-1
 assert all(0<=x<7 for x in a[1:])
 b=[]
 for c in range(7):
    s=[i for i in range(1,n+1) if a[i]==c]
    for j,x in enumerate(s):
        for y in s[j:]:
            if x+y>n:break
            if a[x+y]==c:b.append((x,y,x+y,c))
 return sorted(b)
if __name__=='__main__':
 for name in ['../base.json']+[f'pal{p}.json'for p in range(1779,1787)]:
    a=read(name)
    v=audit(a)
    print(name,'sha256',hashlib.sha256(Path(name).read_bytes()).hexdigest(),'n',len(a)-1,'bad',len(v),v)
    if name=='pal1780.json':
        assert v==[(537,537,1074,6),(537,706,1243,6)]
        check=json.load(open('diagnose.json'))
        assert not check['valid'] and check['value']==1779 and check['omitted']==0 and len(check['violations'])==2
