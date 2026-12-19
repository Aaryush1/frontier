#include "dom.cpp"
// Initially add every constraint with at least two old entries, including loops.
// More constraints are added as violated by candidate assignments. This lazy
// generation is complete for a SAT answer only after a full check of all triples.
extern "C" int prepare(int cap,D* d,int* out,int* phase){
 if(reduce(cap,d,nullptr,nullptr)<0)return -1;
 int p=0;
 for(int i=1;i<=N;i++){
  phase[i]=i*7+a[i];
  for(int x=d[i];x;x&=x-1) out[p++]=i*7+__builtin_ctz(x);
  out[p++]=0;
  for(int x=d[i];x;x&=x-1)for(int y=x&(x-1);y;y&=y-1){
   out[p++]=-i*7-__builtin_ctz(x);
   out[p++]=-i*7-__builtin_ctz(y);
   out[p++]=0;
  }
 }
 for(auto [i,j,k]:live){
  int c=a[i]==a[j]||a[i]==a[k]?a[i]:a[j]==a[k]?a[j]:-1;
  if(c<0||!(d[i]&d[j]&d[k]&(1<<c)))continue;
  out[p++]=-i*7-c;
  if(i!=j)out[p++]=-j*7-c;
  out[p++]=-k*7-c;
  out[p++]=0;
 }
 return p;
}
extern "C" int refine(D* d,D* word,int* out){
 int p=0;
 for(auto [i,j,k]:all){
  if(word[i]!=word[j]||word[i]!=word[k])continue;
  int c=word[i];
  assert(d[i]&d[j]&d[k]&(1<<c));
  out[p++]=-i*7-c;
  if(j!=i)out[p++]=-j*7-c;
  out[p++]=-k*7-c;
  out[p++]=0;
 }
 return p;
}
