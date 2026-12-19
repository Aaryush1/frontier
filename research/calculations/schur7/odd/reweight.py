from pathlib import Path
s=Path('walk.cpp').read_text()
s=s.replace("using namespace std;","using namespace std;\nstatic int W=5;")
s=s.replace("cost[i][C[a]]++;","cost[i][C[a]]+=i<M&&a<M?W:1;")
s=s.replace("score+=C[a]==C[b]&&C[a]==C[c];","if(C[a]==C[b]&&C[a]==C[c])score+=c<M?W:1;")
s=s.replace("if(a==b){\n   cost", "int w=i<M&&a<M?W:1;\n  if(a==b){\n   cost")
for x in ['a','b']:
 s=s.replace('cost['+x+'][u]--','cost['+x+'][u]-=w').replace('cost['+x+'][t]++','cost['+x+'][t]+=w')
s=s.replace("assert(bad==score);","assert(bad+(W-1)*first==score);")
s=s.replace('out("near.txt")','out("near"+to_string(W)+".txt")')
s=s.replace("int rounds=argc", "W=argc>3?atoi(argv[3]):5;\n int rounds=argc")
Path('weighted.cpp').write_text(s)
