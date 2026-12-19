/*
  One inserted position p after modular multiplier k, padded to N=1779.
  Count disjoint old conflicts to obtain a rigorous lower bound on edits.
  Each triple of original indices remains a conflict for one whole interval
  of p. At each p greedily collect disjoint triples, longest-lived first,
  and use the certificate over the interval up to first expiry.
*/
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
using namespace std;
constexpr int M=1779;
struct triple {short l,x,y,z;};
vector<triple> ending[M+1];
int hit[M+1],epoch=0,c[M+1],a[M+1];
int main(int argc,char**argv){
 int R=argc>1?atoi(argv[1]):48;
 string raw;cin>>raw;assert(raw.size()==M-1);
 for(int i=1;i<M;i++)a[i]=raw[i-1]-'0';
 a[0]=-1;
 for(int y=1;y<M;y++)for(int x=1;x<=y;x++)assert(a[x]!=a[y]||a[x]!=a[(x+y)%M]);
 array<int,7> direct{};
 for(int x=1;2*x<=M;x++)if(a[x]==a[M-x])++direct[a[x]];
 int directLB=*min_element(direct.begin(),direct.end());
 ofstream out("survivors-r"+to_string(R)+".tsv");
 out<<"k\tp\tgreedy\n";
 long long units=0,total=0,excluded=0,tail=0,complement=0;
 map<int,long long> survivors;
 int stop=min(M,M-directLB+R);
 for(int k=1;k<M;k++)if(gcd(k,M)==1){
  ++units;total+=M;
  for(int i=1;i<M;i++){c[i]=a[k*i%M];ending[i].clear();}
  for(short x=1;2*x<=M;x++)for(short y=x;x+y<=M;y++)if(c[x]==c[y]){
    // Both summands before gap, sum shifted from old z=x+y-1.
    if(x>1&&c[x+y-1]==c[x])ending[x+y-1].push_back({short(y+1),x,y,short(x+y-1)});
    // Both summands after gap, sum shifted from old z=x+y+1.
    if(x+y<=M-2&&c[x+y+1]==c[x])ending[x].push_back({1,x,y,short(x+y+1)});
  }
  // End color d enforces one changed position in each monochromatic
  // d-colored complementary pair (u,M-u) strictly before the gap.
  // These pairs are disjoint from every matched old conflict whose
  // original color is not d.
  array<int,7> prefix[M+1]{};
  for(int p=2;p<=M;p++){
    prefix[p]=prefix[p-1]; int y=p-1, x=M-y;
    if(x<=y&&c[x]==c[y])++prefix[p][c[y]];
  }
  tail+=M-stop;
  for(int p=1;p<=stop;){
    ++epoch;
    int count=0,end=p-1;array<int,7> by{};
    for(int z=M-1;z>=p&&count<=R;--z){
      for(auto e:ending[z])if(e.l<=p&&hit[e.x]!=epoch&&hit[e.y]!=epoch&&hit[e.z]!=epoch){
        hit[e.x]=hit[e.y]=hit[e.z]=epoch;
        ++by[c[e.x]]; if(++count>R){end=min(stop,z);break;}
      }
    }
    if(count>R){assert(end>=p);excluded+=end-p+1;p=end+1;}
    else if([&](){
      for(int d=0;d<7;d++)if(count-by[d]+prefix[p][d]<=R)return false;
      return true;
    }()){++complement;++p;}
    else {out<<k<<'\t'<<p<<'\t'<<count<<'\n';++p;++survivors[k];}
  }
 }
 cout<<"radius="<<R<<" units="<<units<<" slots="<<total<<" tail="<<tail<<" matching="<<excluded
     <<" complementary="<<complement<<" pending="<<total-tail-excluded-complement<<" surviving_k="<<survivors.size()<<endl;
 int listed=0; for(auto [k,n]:survivors)if(listed++<15)cout<<k<<":"<<n<<" ";cout<<endl;
}
