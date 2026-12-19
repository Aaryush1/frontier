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
 vector<int> members[C];
 int orig[N+1], changed[C]={};
 int pc[N+1][C], seen[N+1]={};

 int turn=0;
 vector<array<unsigned short,N+1>> partner=vector<array<unsigned short,N+1>>(N+1);
 int hit[N+1]={}, epoch=0;
 vector<int> occupied,modified;
 // pc[v][c] disjoint pairs of originally c-colored vertices, each
 // needing at least one change if v receives new color c.
 void precompute(int v){
   if(seen[v]==turn) return;
   seen[v]=turn;
   int* lo=pc[v];
   auto& link=partner[v];link.fill(0);
   fill(lo,lo+C,0); ++token;
   auto count_edge=[&](int x,int y){
     if(orig[x]==orig[y] && stamps[x]!=token && stamps[y]!=token){
       link[x]=y;link[y]=x;
       ++lo[orig[x]]; stamps[x]=stamps[y]=token;
     }
   };
   if(v+v<=N)count_edge(2*v,2*v);
   if((v&1)==0)count_edge(v/2,v/2);
   for(int x=N-v;x>0;x--) if(x!=v) count_edge(x,x+v);
   for(int x=1;x+x<v;x++)count_edge(x,v-x);
   lo[orig[v]]=N+1;
 }
 void init(const string& seed, int kk, const vector<edge>& cyclic) {
  P=seed.size()+1; k=kk; nodes=0; bad.clear();
  vector<int> inverse(P);
  for(int i=1; i<P; ++i) {
   int j=k*i%P;
   if(i<=N) a[i]=seed[j-1]-'0';
   inverse[j]=i;
  }
  ++turn; copy(a,a+N+1,orig);
  for(auto& m:members)m.clear();
  for(int x=1;x<=N;x++) members[orig[x]].push_back(x);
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

 int lower(const vector<edge>& L,int *by){
  ++token;
  int disjoint=0;
  ++epoch;
  occupied=modified;
  for(int v:occupied)hit[v]=epoch;
  for(const auto& e:L){
   bool free=false,blocked=false;
   for(int v:e) if(!fixed[v]){
    if(stamps[v]==token) blocked=true;
    free=true;
   }
   if(!free) return N+1;
   if(blocked) continue;
   for(int v:e) if(!fixed[v]&&hit[v]!=epoch){stamps[v]=token;hit[v]=epoch;occupied.push_back(v);}
   ++disjoint;++by[a[e[0]]];
  }
  return disjoint;
 }

 using demand=array<int,C>;
 // Each unsatisfied conflict has a supporter v moving to some c.
 // demand[c] counts minimum extra changes in source class c, beyond
 // the base greedy matching. Feasible source budgets must satisfy at
 // least one of these thresholds per conflict. On budget exhaustion
 // report possible, so this filter never rejects untested branches.
 bool cover(const vector<demand>& req,demand& assigned,int left,int& budget){
  if(--budget<0)return true;
  const demand* choice=nullptr;
  int best=C+1,hard=0;
  for(const demand& e:req){
    int ways=0,hardness=N+1;
    bool ok=false;
    for(int c=0;c<C;c++){
      int cost=e[c]-assigned[c];
      if(cost<=0){ok=true;break;}
      ways+=cost<=left;
      hardness=min(hardness,cost);
    }
    if(ok)continue;
    if(!ways)return false;
    if(ways<best||(ways==best&&hardness>hard)){choice=&e;best=ways;hard=hardness;}
  }
  if(!choice)return true;
  for(int c=0;c<C;c++){
    int delta=(*choice)[c]-assigned[c];
    if(delta>left)continue;
    assigned[c]+=delta;
    bool ans=cover(req,assigned,left-delta,budget);
    assigned[c]-=delta;
    if(ans)return true;
  }
  return false;
 }
 void alternatives(int v, int c, const vector<edge>& current, vector<edge>& out) {
  out.reserve(current.size()+2*pc[v][c]+10);
  for(auto e:current) if(e[0]!=v&&e[1]!=v&&e[2]!=v)out.push_back(e);
  if(2*v<=N&&a[2*v]==c)out.push_back({v,v,v+v});
  for(int x:members[c])if(a[x]==c){
   if(x+x<=v&&a[v-x]==c)out.push_back({x,v-x,v});
   if(x+v<=N&&a[x+v]==c)out.push_back({x,v,x+v});
  }
 }

 int bound(const vector<edge>& current, int remain=0, bool stats=false) {
  if(current.empty()) publish();
  if(++nodes>limit) return -1;
  int by[C]={};
  int low=lower(current,by); if(low>remain)return low;
  edge choice=current.front();
  int nfree=999,hardest=0;
  array<demand,3> chosen_cost{},local_cost{};
  auto eval=[&](int v,demand& out){
    precompute(v);
    // Count static obstruction pairs disjoint from already changed vertices
    // and the free endpoints used by the current greedy matching.
    // Each such pair forces an additional change. Distinct source colors
    // require disjoint hitting sets, so their lower bounds may be added.
    const auto& link=partner[v];
    for(int c=0;c<C;c++)out[c]=low+pc[v][c];
    for(int u:occupied)if(int w=link[u]; w&&(w>=u||hit[w]!=epoch))
       --out[orig[u]];
  };
  vector<demand> req;
  for(auto e:current) {
    demand ds;ds.fill(N+1);
    int w=0,min_cost=N+1;
    for(int j=0;j<3;j++){
     int v=e[j]; if(fixed[v]||(j==1&&v==e[0]))continue;
     eval(v,local_cost[j]);
     for(int c=0;c<C;c++) if(c!=orig[v]){
       int cost=local_cost[j][c];
       ds[c]=min(ds[c],cost-low);
       min_cost=min(min_cost,cost);
       w+=cost<=remain;
     }
    }
    if(!w)return min_cost;
    if(min_cost>low)req.push_back(ds);
    if(w<nfree||(w==nfree&&min_cost>hardest)){choice=e;nfree=w;hardest=min_cost;chosen_cost=local_cost;}
  }
  demand allocated{};
  int work=60;
  if(req.size()>1 && !cover(req,allocated,remain-low,work))return remain+1;
  int best=N+1;
  int freeze[3],nfreeze=0;
  for(int j=0;j<3;j++){
   int v=choice[j];
   if(fixed[v]) continue;
   int old=a[v];
   vector<edge> alts;
   fixed[v]=true; freeze[nfreeze++]=v;
   for(int c=0;c<C;c++)if(c!=old){
    int cost=chosen_cost[j][c];
    if(cost<=remain){
      if(cost>low&&!req.empty()){
        int work=15;
        allocated[c]=cost-low;
        bool ok=cover(req,allocated,remain-cost,work);
        allocated[c]=0;
        if(!ok){best=min(best,remain+1);continue;}
      }
      alts.clear();alternatives(v,c,current,alts);
      members[c].push_back(v);modified.push_back(v);
      a[v]=c; ++changed[old];
      int b=bound(alts,remain-1);
      members[c].pop_back();modified.pop_back();
      --changed[old]; a[v]=old;
      if(b<0){while(nfreeze)fixed[freeze[--nfreeze]]=false;return -1;}
      cost=b+1;
    }
    best=min(best,cost);
   }
   // Later branches only need solutions in which v remains unchanged.
  }
  while(nfreeze)fixed[freeze[--nfreeze]]=false;
  return best;
 }

};
int main(int argc,char** argv){
 int radius=argc>1?atoi(argv[1]):0;
 long long limit=argc>2?atoll(argv[2]):100000;
 int first=argc>3?atoi(argv[3]):1780,last=argc>4?atoi(argv[4]):1786;
 bool verbose=argc>6;
 vector<vector<bool>> todo(last+1,vector<bool>(last,argc<=5));
 if(argc>5){
   ifstream in(argv[5]);assert(in);
   string hdr;getline(in,hdr);
   int P,k,conf,b;long long n;
   while(in>>P>>k>>conf>>b>>n)if(P>=first&&P<=last&&b<0)todo[P][k]=true;
 }
 ofstream rows("overlap-r"+to_string(radius)+".tsv");rows<<"P\tk\tconflicts\tbound\tnodes\n";
 for(int P=first;P<=last;P++){
 string seed; ifstream in("seeds/"+to_string(P)+".txt"); in>>seed; assert(int(seed.size())==P-1);
 vector<edge> cyclic;
 bool symmetric=true; for(int x=1;x<P;x++) {
  if(seed[x-1]!=seed[P-x-1])symmetric=false;
  for(int y=x;y<P;y++)if(int z=(x+y)%P;z && seed[x-1]==seed[y-1]&&seed[x-1]==seed[z-1])cyclic.push_back({x,y,z});
 }
 long long nodes=0; int count=0,cut=0,mini=N+1,kwin=0,conf=999;
 Solver S; S.limit=limit;
 // k and -k give identical seeds if symmetric
 for(int k=1;k*(symmetric?2:1)<P;k++) if(todo[P][k]&&gcd(k,P)==1) {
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
 return 0;
}
