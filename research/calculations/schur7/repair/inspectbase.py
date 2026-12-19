import json,collections,itertools
def read(fn='../base.json'):return [-1]+json.load(open(fn))['colors']
C=read()
def conflicts(c):
 return [(i,j,i+j,c[i]) for i in range(1,(len(c)-1)//2+1) for j in range(i,len(c)-i) if c[i]==c[j]==c[i+j]]
if __name__=='__main__':
 print([(i,C[i],C[-i])for i in range(1,len(C))if C[i]!=C[-i]])
 for w in [89,186,179]:
  for i in range(1,675,w):print(i,''.join(map(str,C[i:i+w])))
 for d in [1,2,3,4,5,6,9,12,18,21,30]:
  c=C[:890]+[6]*d+C[890:]; b=conflicts(c)
  print('ins',d,len(b),collections.Counter(t[3] for t in b),b[:10])
