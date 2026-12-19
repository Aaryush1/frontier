#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
int main(int argc,char**argv){
 int target=argc>1?stoi(argv[1]):100000000;
 const int N=target+4096;
 vector<int> g(N+1);
 long long gaps=0,single=0,pairs=0,tests=0,hits=0;
 int minpf=10000000,minm=1,x0=0; int prev=2, widest=0, last=0;
 vector<int> idx(257,-1); int next=0;
 // g stores the greatest prime divisor. Remove factors until none remain.
 auto support = [&](int v) {
    uint64_t mask=0;
    while (v>1) {
       int p=g[v];
       assert(p>=2 && p<=256 && idx[p]>=0 && idx[p]<64);
       mask |= uint64_t(1)<<idx[p];
       v/=p;
    }
    return mask;
 };
 for(int q=2;q<=N;++q) if(!g[q]){
    if(q<=256)idx[q]=next++;
    for(int x=q;x<=N;x+=q)g[x]=q;
    if(q==17) {
       assert((support(5)|support(6)|support(7)) ==
              (support(14)|support(15)|support(16)));
    }
    if(q==2)continue;
    ++gaps;
    int m=q-prev-3;
    assert(m<=256 && next<64);
    widest=max(widest,q-prev);
    vector<int> start;
    for(int x=prev+2;x+2<q;x++){
       int pf=max({g[x],g[x+1],g[x+2]});
       if(m>=6 && 1LL*pf*minm<1LL*minpf*m){minpf=pf;minm=m;x0=x;}
       if(g[x]<=m&&g[x+1]<=m&&g[x+2]<=m)start.push_back(x);
    }
    if(!start.empty()){++single;last=prev;}
    if(!start.empty()&&start.back()>=start.front()+3){
      ++pairs;
      for(int l:start)for(int r:start)if(r>=l+3 && l<=target+1){
        uint64_t left=0;
        for(int i=l;i<r&&g[i]<=m;i++){
          left|=support(i);
          if(i<l+2)continue;
          uint64_t right=0;
          for(int j=r;j<q&&j-r<=i-l&&g[j]<=m;j++){
            right|=support(j);
            if(j<r+2) continue;
            ++tests;
            if(left==right){++hits;cout<<"hit "<<l-1<<" "<<r-1<<" "<<i-l+1<<" "<<j-r+1<<"\n";}
          }
        }
      }
    }
    prev=q;
    if(q>target)break;
 }
 assert(prev>target);
 cout<<"smallest triple ratio for m>=6 "<<minpf<<"/"<<minm<<" at "<<x0<<"\n";
 cout<<"target "<<target<<" final prime "<<prev<<" gaps "<<gaps<<" max gap "<<widest
     <<" with smooth triple "<<single<<" last such gap starts "<<last<<" with disjoint smooth triples "<<pairs
     <<" support checks "<<tests<<" counterexamples "<<hits<<"\n";
}
