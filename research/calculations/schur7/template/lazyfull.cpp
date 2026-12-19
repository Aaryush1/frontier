#include <array>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint16_t;
using D=uint8_t;
struct Triple {U i,j,k;};
static vector<Triple> cons;
static int n=-1;
extern "C" int reduce(int N,D *d,int *buf){
 if(n!=N){
   n=N;cons.clear();
   for(int i=1;i<n;i++)for(int j=i;j<n-i;j++)cons.push_back({U(i),U(j),U(i+j)});
 }
 static vector<Triple> live;
 live.clear();
 bool change=false;
 int step=0;
 do{
  change=false;
  size_t idx=0;
  for(auto [a,b,c]:step?live:cons){
   int m=d[a]&d[b]&d[c];
   if(!m)continue;
   if((d[a]==m && !(m&(m-1))) || (a==b && b==c)){
    if(a==b||d[b]==m){
      if(!(d[c]^=m))return -1;
      change=true; continue;
    }
    if(b==c||d[c]==m){
      if(!(d[b]^=m))return -1;
      change=true; continue;
    }
   }
   if((d[c]==m && !(m&(m-1))) && (a==b||d[b]==m)){
     if(!(d[a]^=m))return -1;
     change=true;continue;
   }
   if(!step)live.push_back({a,b,c});
   else live[idx]={a,b,c};
   ++idx;
  }
  live.resize(idx);step++;
 }while(change);
 int p=0;
 auto one=[&](U i){return d[i]&(d[i]-1);};
 for(int i=1;i<n;i++){
  if(!d[i])return -1;
  if(!one(i))continue;
  for(int x=0;x<7;x++)if(d[i]>>x&1)buf[p++]=i*7+x;
  buf[p++]=0;
 }
 for(auto [a,b,c]:live){
   if(a!=b && one(a) && one(b) && one(c)) continue;
   for(int m=d[a]&d[b]&d[c];m;m&=m-1){
    int x=__builtin_ctz(m);
    if (one(a))buf[p++]=-a*7-x;
    if(a!=b&&one(b))buf[p++]=-b*7-x;
    if(c!=b&&one(c))buf[p++]=-c*7-x;
    buf[p++]=0;
   }
 }
 return p;
}
