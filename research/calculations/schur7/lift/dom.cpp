// Search ordinary (not reflected) Schur words by per-position collision budget.
// f(i,c) is a matching lower bound on the number of original c entries
// that must change if i is recolored c. Use f <= t as the domain, independent of
// the number of actual recolorings. This includes the radius-(t+1) Hamming ball.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
constexpr int N=1779;
static int loss[N+1][7];
static int a[N+1];
struct T{uint16_t i,j,k;};
static vector<T> all,live;
using D=uint8_t;
static int turns=0;
extern "C" void init(const char* seed,int P,int u){
 if(all.empty()){
  for(int i=1;2*i<=N;i++)for(int j=i;i+j<=N;j++)
   all.push_back({uint16_t(i),uint16_t(j),uint16_t(i+j)});
 }
 for(int i=1;i<=N;i++)a[i]=seed[u*i%P-1]-'0';
 int stamp[N+1]={0};
 for(int i=1;i<=N;i++){
  fill(loss[i],loss[i]+7,0);
  auto mark=[&](int j,int k){
   if(stamp[j]!=i && stamp[k]!=i && a[j]==a[k]) {
    ++loss[i][a[j]]; stamp[j]=stamp[k]=i;
   }
  };
  // loops first, then disjoint edges in the +/-i chains
  if(2*i<=N)mark(2*i,2*i);
  if(!(i&1))mark(i/2,i/2);
  for(int j=N-i;j>0;j--)if(j!=i)mark(j,j+i);
  for(int j=1;j*2<i;j++)mark(j,i-j);
  loss[i][a[i]]=0;
 }
}
static bool one(int x){return (x&(x-1))==0;}
extern "C" int reduce(int cap,D* d,int* out,int* phase){
 for(int i=1;i<=N;i++){
  d[i]=0;
  for(int c=0;c<7;c++)if(loss[i][c]<=cap)d[i]|=1<<c;
 }
 live.clear(); bool changed;
 int r=0;
 do{
  changed=false;
  int pos=0;
  for(auto t:r?live:all){
   int i=t.i,j=t.j,k=t.k;
   int v=d[i]&d[j]&d[k];
   if(!v)continue;
   if(one(v)){
    bool x=d[i]==v,y=d[j]==v,z=d[k]==v;
    int h=(x&&y)?k:(z&&(x||i==j))?j:(z&&y)?i:0;
    if(h){
     d[h]^=v;if(!d[h])return -1;
     changed=true;continue;
    }
   }
   if(!r)live.push_back(t);
   else live[pos]=t;
   ++pos;
  }
  live.resize(pos);r++;
 }while(changed);
 if(!out)return int(live.size());
 int p=0;
 for(int i=1;i<=N;i++){
  phase[i]=0;
  if(one(d[i])) continue;
  phase[i]=i*7+a[i];
  for(int x=d[i];x;x&=x-1)out[p++]=i*7+__builtin_ctz(x);
  out[p++]=0;
 }
 for(auto [i,j,k]:live)for(int x=d[i]&d[j]&d[k];x;x&=x-1){
  int c=__builtin_ctz(x);
  if(!one(d[i]))out[p++]=-i*7-c;
  if(!one(d[j])&&j!=i)out[p++]=-j*7-c;
  if(!one(d[k]))out[p++]=-k*7-c;
  out[p++]=0;
 }
 return p;
}
