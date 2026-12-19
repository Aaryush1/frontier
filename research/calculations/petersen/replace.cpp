// Test all bijections replacing one F in the 52-vertex graph of
// Goedgebeur et al., arXiv:2608.10028, by a connected cubic 5-pole.
#include <bits/stdc++.h>
using namespace std;
using color3=array<int,3>;
using pins=array<int,5>;
using mask=__uint128_t;
vector<color3> stars;
int meet[15][15];
vector<array<int,2>> next2[15];
vector<pins> perms;
constexpr int cap=15*15*15*15*15;
bool existsContext[cap];
mask use[cap];
bool cached[cap];
int enc(pins p){
  int h=0;
  for(int x:p){ assert(0<=x&&x<15); h=15*h+x; }
  return h;
}
pins permutePins(pins p, pins o){
  return {p[o[0]],p[o[1]],p[o[2]],p[o[3]],p[o[4]]};
}
mask accepts(pins p) {
  int h=enc(p);
  if(!cached[h]){
    cached[h]=true;
    for(int i=0;i<120;i++)
      if(existsContext[enc(permutePins(p,perms[i]))]) use[h]|=mask(1)<<i;
  }
  return use[h];
}
void init(){
  pins pi{0,1,2,3,4};
  do{ perms.push_back(pi); }while(next_permutation(pi.begin(),pi.end()));
  memset(meet,-1,sizeof(meet));
  // Outer 5-cycle, inner star, spokes.
  for(int i=0;i<5;i++)for(int j=0;j<2;j++){
    color3 t={5*j+i, 5*j+(i+4-j)%5, 10+i};
    sort(t.begin(),t.end());
    do{
      stars.push_back(t);
      meet[t[0]][t[1]]=t[2];
      next2[t[0]].push_back({t[1],t[2]});
    }while(next_permutation(t.begin(),t.end()));
  }
}
struct Pole {
  vector<color3> inc,seq;
  int v[64],n=0,e=0;
  long long steps=0,count=0;
  void readGraph(string g){
    inc.clear();seq.clear();e=0;n=g[0]-63;inc.resize(n);
    vector<int> d(n,0);
    int k=0;
    for(int b=1;b<n;b++)for(int a=0;a<b;a++,k++){
      if(!((g[1+k/6]-63)&(32>>(k%6))))continue;
      assert(d[a]<3&&d[b]<3);
      inc[a][d[a]++]=inc[b][d[b]++]=e++;
    }
    for(int i=0;i<n;i++)while(d[i]<3)inc[i][d[i]++]=e++;
    assert(2*e==3*n+5);
    // Pick vertices with the most incident edges already assigned.
    vector<bool> done(n),seen(e);
    for(int i=0;i<n;i++){
      int a=-1,best=-1;
      for(int j=0;j<n;j++)if(!done[j]){
        int sc=0;
        for(int x:inc[j])sc+=10*seen[x]+(x>=e-5);
        if(sc>best)best=sc,a=j;
      }
      done[a]=true;
      auto t=inc[a];
      sort(t.begin(),t.end(),[&](int x,int y){return seen[x]>seen[y];});
      seq.push_back(t);
      for(int x:t)seen[x]=true;
    }
  }
  template<class T>bool visit(int i,T&out){
    steps++;
    if(i==n){count++;return out(v);}
    auto [a,b,c]=seq[i];
    if(v[a]<0){
      for(auto [x,y,z]:stars){
        v[a]=x;v[b]=y;v[c]=z;
        if(visit(i+1,out))return true;
      }
      v[a]=v[b]=v[c]=-1;
    }else if(v[b]<0){
      for(auto [x,y]:next2[v[a]]){
        v[b]=x;v[c]=y;
        if(visit(i+1,out))return true;
      }
      v[b]=v[c]=-1;
    }else{
      int u=meet[v[a]][v[b]];
      if(u<0)return false;
      int old=v[c];
      if(old>=0&&old!=u)return false;
      v[c]=u;
      if(visit(i+1,out))return true;
      v[c]=old;
    }
    return false;
  }
  mask test(){
    mask missing=(mask(1)<<120)-1;
    auto finish=[&](int* v) {
      missing &= ~accepts({v[e-5],v[e-4],v[e-3],v[e-2],v[e-1]});
      return missing==0;
    };
    fill_n(v,64,-1);
    // It suffices to exhibit one actual completion per bijection.
    for(int j=0;j<3;j++)v[seq[0][j]]=stars[0][j];
    if(!visit(1,finish)) {
      fill_n(v,64,-1);
      visit(0,finish);
    }
    return missing;
  }
};
set<array<int,4>> Wrows;
set<pins> Frows;
void context(){
  // Delete 0 and 5 in Petersen. The outer path is 1,2,3,4
  // and inner path 8,6,9,7. The four stubs are at 1,7,4,8.
  // Colors: outer path 0,1,2; inner 3,4,5; spokes 6..9;
  // stubs 10..13. Each row puts previously seen edges first.
  Pole w;w.n=8;
  // Vertex 7 is joined to spoke from 2. Vertex 6 to spoke from 1.
  // Use the order 1,2,3,6,8,4,9,7.
  w.seq={{0,6,10},{0,1,7},{1,2,8},{6,3,4},{3,8,13},
         {2,9,12},{4,9,5},{5,7,11}};
  fill_n(w.v,64,-1);
  auto rec=[](int *v){Wrows.insert({v[10],v[11],v[12],v[13]});return false;};
  w.visit(0,rec);
  cerr<<"W colorings "<<w.count<<", boundary "<<Wrows.size()<<"\n";
  for(auto a:Wrows)for(auto b:Wrows){
    if(a[3]!=b[0])continue;
    int g=meet[a[2]][b[1]];
    if(g>=0)Frows.insert({a[0],b[3],a[1],b[2],g});
  }
  cerr<<"F boundary "<<Frows.size()<<"\n";
  for(auto a:Frows)for(auto b:Frows){
    if(a[2]!=b[0]||a[3]!=b[1])continue;
    int g=meet[a[4]][b[4]];
    if(g>=0)existsContext[enc({b[2],b[3],a[0],a[1],g})]=true;
  }
  int hits=0;for(auto f:Frows)hits+=existsContext[enc(f)];
  cerr<<"two-F context "<<count(existsContext,existsContext+cap,true)
      <<", compatible F rows "<<hits<<"\n";
  assert(!hits && !Frows.empty());
}
int main(){
  init();context();
  string s;
  long long num=0,bad=0;Pole p;
  while(cin>>s){
    p.readGraph(s);
    mask miss=p.test();
    num++;
    if(miss)for(int i=0;i<120;i++)if(miss>>i&1){
      bad++;
      cout<<s<<" ";for(auto j:perms[i])cout<<j; cout<<"\n";
    }
  }
  cerr<<"poles "<<num<<" orders "<<num*120<<" noncolorable "<<bad
      <<" DFS nodes "<<p.steps<<" completed assignments "<<p.count<<"\n";
  return 0;
}
