"""Compare C++ bounded search with exhaustive enumeration of small Schur colorings."""
from pathlib import Path
import subprocess, tempfile
import sys
s=Path(sys.argv[1] if len(sys.argv)>1 else "strong.cpp").read_text()
s=s[:s.index('int main(')]
s=s.replace("N=1779, C=7","N=13, C=3")
s=s[:s.index('  ofstream out(')] + '  throw true;\n }\n' + s[s.index(' int lower('):]
s+='''
#include <random>
vector<string> solutions;
void gen(string pref){
 if(pref.size()==N) {solutions.push_back(pref);return;}
 int v=pref.size()+1;
 for(int c=0;c<C;c++){
  bool ok=true;
  for(int x=1;x+x<=v;x++) if(pref[x-1]==pref[v-x-1]&&pref[x-1]=='0'+c)ok=false;
  if(ok)gen(pref+char('0'+c));
 }
}
int main(){
 gen(""); assert(!solutions.empty());
 mt19937 rng(841638);
 int tests=0;
 for(int t=0;t<1000;t++){
   int P=N+1+rng()%8;
   string seed; for(int x=1;x<P;x++)seed+=char('0'+rng()%C);
   int k=1+rng()%(P-1); while(gcd(k,P)!=1)k=1+rng()%(P-1);
   vector<edge> cyclic;
   for(int x=1;x<P;x++)for(int y=x;y<P;y++)if(int z=(x+y)%P;z&&seed[x-1]==seed[y-1]&&seed[x-1]==seed[z-1])cyclic.push_back({x,y,z});
   int best=N+1;
   for(auto sol:solutions){
      int d=0;
      for(int i=1;i<=N;i++)d+=sol[i-1]!=seed[k*i%P-1];
      best=min(best,d);
   }
   Solver S;
   for(int r=max(0,best-1);r<=best;r++) {
     S.init(seed,k,cyclic);++tests;
     bool found=false;
     try { int out=S.bound(S.bad,r,true); assert(out>r && out<=best); }
     catch(bool ok){found=ok;}
     assert(found==(r==best));
   }
 }
 cout<<"Passed "<<tests<<" exact radius decisions for N=13, C=3, exhaustive colorings="<<solutions.size()<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as td:
 path=Path(td)
 (path/"test.cpp").write_text(s)
 subprocess.run(["g++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
 subprocess.run([str(path/"test")],check=True)
