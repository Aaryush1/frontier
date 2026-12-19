from collections import Counter, defaultdict
def read(g):
    n=ord(g[0])-63
    edges=[]
    k=0
    d=[3]*n
    for b in range(n):
        for a in range(b):
            if (ord(g[1+k//6])-63) & (32>>(k%6)):
                edges.append((a,b))
                d[a]-=1;d[b]-=1
            k+=1
    st=[a for a in range(n) for _ in range(d[a])]
    assert len(st)==5
    return n,edges,st
def blocked(n,edges,st):
    for i,e in enumerate(edges):
        S=set(st)
        for _ in range(n):
            for j,(a,b) in enumerate(edges):
                if j!=i and (a in S or b in S): S.update([a,b])
        if len(S)<n:return e
def main():
    d=defaultdict(set)
    for l in open('miss.txt'):
        a,b=l.split()
        d[a].add(b)
    print('unmatched by order, number of attachments, forced bridge',Counter((ord(g[0])-63,len(l),bool(blocked(*read(g)))) for g,l in d.items()))
    for g,l in d.items():
        if not blocked(*read(g)):
            print(g,sorted(l)[0],read(g))
if __name__=='__main__':main()
