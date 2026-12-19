#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=1779, C=7;
using edge=array<int,3>; // unordered incidence triple including repetitions
struct Solver {
 int a[N+1]={-1};
 bool fixed[N+1]={};
 int stamps[N+1]={},token=0;
 long long nodes=0,limit=(1ll<<62);
 vector<edge> bad;
 int P,k;
 void init(const string& seed, int kk, const vector<edge>& cyclic) {
  P=seed.size()+1; k=kk; nodes=0; bad.clear();
  vector<int> inverse(P);
  for(int i=1; i<P; ++i) {
   int j=k*i%P;
   if(i<=N) a[i]=seed[j-1]-'0';
   inverse[j]=i;
  }
  for(auto e:cyclic) {
   for(int& u:e)u=inverse[u];
   if(e[0]+e[1]!=e[2] || e[2]>N) continue;
   assert(a[e[0]]==a[e[1]] && a[e[0]]==a[e[2]]);
   if(e[0]>e[1])swap(e[0],e[1]);
   bad.push_back(e);
  }
 }
 void publish() {
  for(int x=1;x<=N;x++) for(int y=x;x+y<=N;y++) assert(a[x]!=a[y] || a[x]!=a[x+y]);
  ofstream out("winner.json");
  out<<"{\"colors\":[";
  for(int x=1;x<=N;x++) out<<(x>1?",":"")<<a[x];
  out<<"]}\n"; out.close();
  cerr<<"SUCCESS P="<<P<<" k="<<k<<endl;
  exit(0);
 }
 int lower(const vector<edge>& L) {
  ++token;
  int disjoint=0;
  for(const auto& e:L){
   bool free=false,blocked=false;
   for(int v:e) if(!fixed[v]){
    if(stamps[v]==token) blocked=true;
    free=true;
   }
   if(!free) return N+1;
   if(blocked) continue;
   for(int v:e) if(!fixed[v])stamps[v]=token;
   ++disjoint;
  }
  return disjoint;
 }
 void alternatives(int v, const vector<edge>& current, array<vector<edge>,C>& next) {
  // For each color c != a[v], collect all bad edges created by v=c.
  for(auto e:current) if(e[0]!=v&&e[1]!=v&&e[2]!=v)
    for(auto& l:next)l.push_back(e);
  for(int x=1;x+x<=v;x++) if(a[x]==a[v-x]) next[a[x]].push_back({x,v-x,v});
  for(int x=1;x+v<=N;x++){
   if(x==v) next[a[x+v]].push_back({v,v,x+v});
   else if(a[x]==a[x+v])next[a[x]].push_back({x,v,x+v});
  }
 }
 int bound(const vector<edge>& current, int remain=0, bool stats=false) {
  if(current.empty()) publish();
  if(++nodes>limit) return -1;
  int low=lower(current); if(low>remain && !stats)return low;
  int best=N+1;
  edge choice=current.front();
  int nfree=4;
  for(auto e:current) {
    int w=(!fixed[e[0]])+(!fixed[e[1]]&&e[0]!=e[1])+(!fixed[e[2]]);
    if(w<nfree){choice=e;nfree=w;}
  }
  if(nfree==0) return N+1;
  for(int j=0;j<3;j++){
   int v=choice[j];
   if(fixed[v]||(j==1&&v==choice[0])) continue;
   int old=a[v];
   array<vector<edge>,C> alts;
   alternatives(v,current,alts);
   fixed[v]=true;
   for(int c=0;c<C;c++)if(c!=old){
    int cost=1+lower(alts[c]);
    if(cost<=remain){
      a[v]=c; int b=bound(alts[c],remain-1);a[v]=old;
      if(b<0){fixed[v]=false;return -1;}
      cost=b+1;
    }
    best=min(best,cost);
   }
   fixed[v]=false;
  }
  return best;
 }
};
int main(int argc,char** argv){
 int radius=argc>1?atoi(argv[1]):0;
 long long limit=argc>2?atoll(argv[2]):100000;
 bool verbose=argc>3;
 ofstream rows("repair-r"+to_string(radius)+".tsv");rows<<"P\tk\tconflicts\tbound\tnodes\n";
 for(int P=1780;P<=1786;P++){
 string seed; ifstream in("seeds/"+to_string(P)+".txt"); in>>seed; assert(int(seed.size())==P-1);
 vector<edge> cyclic;
 bool symmetric=true; for(int x=1;x<P;x++) {
  if(seed[x-1]!=seed[P-x-1])symmetric=false;
  for(int y=x;y<P;y++)if(int z=(x+y)%P;z && seed[x-1]==seed[y-1]&&seed[x-1]==seed[z-1])cyclic.push_back({x,y,z});
 }
 long long nodes=0; int count=0,cut=0,mini=N+1,kwin=0,conf=999;
 Solver S; S.limit=limit;
 // k and -k give identical seeds
 for(int k=2;k*(symmetric?2:1)<P;k++) if(gcd(k,P)==1) {
  ++count;S.init(seed,k,cyclic); int b=S.bound(S.bad,radius,true);nodes+=S.nodes;
  if(b<0) ++cut;
  else {assert(b>radius); if(b<mini){mini=b;kwin=k;}}
  conf=min(conf,(int)S.bad.size());
  rows<<P<<'\t'<<k<<'\t'<<S.bad.size()<<'\t'<<b<<'\t'<<S.nodes<<'\n';
  if(verbose&&b<=10) cerr<<P<<" "<<k<<" "<<b<<"\n";
 }
 rows.flush();
 cout<<"period="<<P<<" min_conflicts="<<conf<<" total="<<count<<" cutoffs="<<cut<<" radius="<<radius<<" limit="<<limit<<" nodes="<<nodes<<" minimum_bound="<<mini<<" k="<<kwin<<endl;
 }
}
