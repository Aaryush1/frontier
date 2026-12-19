// Exact extension of a fixed length-(m-1) six-colour prefix by a seventh colour.
// Reflect the first half around L/2; if 3 divides L, use separate colours at L/3 and 2L/3.
// Replace all positions above L-2m (and below L/2) by colour 6. No positive-summand
// constraint for this colour then touches them. The extension variables are m+i, 0<=i<=B=L-3m.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
constexpr int W=510;
using D=array<uint8_t,W>;
int L,m,B,E,A[650],na,failAt,limit,deepest;
long long trials=0,branches=0,propagation=0,capped=0;
D dom,ans,initmask;
int pop(int x){return __builtin_popcount(unsigned(x));}
bool one(int x){return (x&(x-1))==0;}
bool verify(const string& f){
 if((int)f.size()!=L)return false;
 for(int i=1;i<L;i++)for(int j=i;i+j<L;j++)if(f[i]==f[j]&&f[i]==f[i+j]){
   cerr<<"FAIL "<<i<<" "<<j<<" "<<i+j<<" "<<L<<" "<<m<<endl;return false;}
 return true;
}
bool saturate(D& d,int u){
 int q[W+2],r=0,f=0;
 auto remove=[&](int i,int x){
  if(!(d[i]&x))return true;
  d[i]^=x;
  if(!d[i]){failAt=i;return false;}
  if(one(d[i]))q[r++]=i;
  return true;
 };
 if(u<0){
  for(int i=0;i<=B;i++){
   if(!d[i])return false;
   if(one(d[i]))q[r++]=i;
  }
 }else q[r++]=u;
 while(f<r){
  int i=q[f++],c=d[i];
  if(c!=64){
   for(int j=0;j<=B;j++){
    if(i==j||!(d[j]&c))continue;
    if((A[abs(i-j)]==c||(i+j>B&&A[m+B-i-j]==c))&&!remove(j,c))return false;
   }
  }
  for(int j=0;j<=B-i;j++){
   if(d[j]!=c && !(j==E&&c==64))continue;
   int k=B-i-j;
   if(i==E&&j==E)continue;
   if(k==E&&c==64)return false;
   if(!remove(k,c))return false;
  }
 }
 deepest=max(deepest,r);
 return true;
}
bool search(D& d,int depth=0){
 if(++na>limit)return false;
 int u=-1,minchoices=10;
 for(int i=0;i<=B;i++)if(!(d[i]&64)&&!one(d[i])&&pop(d[i])<minchoices)
  u=i,minchoices=pop(d[i]);
 // Pick the central missing triple with minimum number of alternatives.
 if(u<0){
  minchoices=100;
  for(int i=0;i<=B/3;i++)if((d[i]&64)||i==E)for(int j=i;j<=(B-i)/2;j++){
   int k=B-i-j;
   if((j!=E&&!(d[j]&64))||(k!=E&&!(d[k]&64))||i==E)continue;
   int score=0,v=-1,best=10;
   for(int t:{i,j,k})if(t!=E&&d[t]!=64){
    int a=pop(d[t])-1;score+=a;
    if(a<best)best=a,v=t;
   }
   if(!score)return false;
   if(score<minchoices){minchoices=score;u=v;}
  }
 }
 if(u<0){
  ans=d;
  for(int i=0;i<=B;i++)if(ans[i]&64)ans[i]=64;
  return true;
 }
 for(int x=d[u];x&&na<=limit;x&=x-1){
  D y=d; y[u]=x&-x;
  if(saturate(y,u)&&search(y,depth+1))return true;
 }
 return false;
}
void profile(const string& base,int n){
 m=n;
 assert(m>W-40);
 for(int i=1;i<m;i++) A[i]=1<<(base[i]-'0');
 initmask.fill(127);
 for(int i=1;i<m;i++)for(int j=max(m-i,i);j<m&&i+j<m+W;j++)
  if(A[i]==A[j])initmask[i+j-m]&=~A[i];
}
int worst=0;
bool trial(const string& base,int l){
 L=l;B=L-3*m;if(B<0||B>=W||B>=m)return false;
 E=B%3==0?B/3:-1;
 dom=initmask;
 if(E>=0)dom[E]&=63;
 for(int j=B/2+1;j<=B;j++)dom[j]&=~A[m+B-2*j];
 na=0;deepest=0;trials++;
 if(!saturate(dom,-1)){propagation++;return false;}
 bool found=search(dom);
 branches+=na;capped+=na>limit;
 if(na>worst){
  worst=na;
  cerr<<"branch record "<<na<<" "<<m<<" "<<L<<" trial "<<trials<<endl;
  ofstream rec("branch.txt");rec<<m<<" "<<L<<" "<<base<<endl;
 }
 if(!found)return false;
 string out=base.substr(0,m);
 for(int i=0;i<=B;i++)out+=char('0'+__builtin_ctz(ans[i]));
 while(int(out.size())<=L/2)out+='6';
 while(int(out.size())<L)out+=out[L-out.size()];
 if(E>=0)out[2*L/3]='6';
 if(!verify(out))abort();
 cout<<"FOUND "<<L-1<<" "<<m<<" "<<base<<endl;
 ofstream of("hit-"+to_string(L-1)+".json");
 of<<"{\"colors\":[";
 for(int i=1;i<L;i++)of<<(i==1?"":",")<<out[i];
 of<<"]}"<<endl;
 return true;
}
int maxm(const string& u){
 int stop=u.size();
 for(int i=1;2*i<stop;i++)for(int j=i;i+j<stop;j++)if(u[i]==u[j]&&u[i]==u[i+j])stop=i+j;
 return stop;
}
int main(int argc,char**argv){
 int lowm=argc>1?atoi(argv[1]):510;
 int lowl=argc>2?atoi(argv[2]):1780;
 int hil=argc>3?atoi(argv[3]):1814;
 limit=argc>4?atoi(argv[4]):500;
 string name=argc>5?argv[5]:"Ese545.txt";
 ifstream file(name);string t,orig="-";while(file>>t)orig+=t;
 int P=orig.size();vector<int> exc;
 for(int i=1;i<P;i++)if(orig[i]!=orig[P-i])exc.push_back(i);
 cerr<<P<<" "<<exc.size()<<endl;
 set<string> seen;
 map<int,long long> stats;
 for(int d=1;d<P;d++)if(gcd(d,P)==1){
  string f="-";for(int i=1;i<P;i++)f+=orig[d*i%P];
  vector<int> J;for(int i=1;i<P;i++)if(f[i]!=f[P-i])J.push_back(i);
  if(J.size()>12)J.clear();
  for(int mask=0;mask<1<<J.size();mask++){
   string u=f;
   for(int i=0;i<int(J.size());i++)if(mask>>i&1)u[J[i]]=f[P-J[i]];
   if(!seen.insert(u).second)continue;
   int mx=maxm(u);
   if(mx<lowm)continue;
   stats[mx]++;
   for(int x=mx;x>=lowm;x--){
    profile(u,x);
    for(int l=lowl;l<=hil;l++)if(trial(u,l))return 0;
   }
  }
  if(d%24==1)cerr<<d<<" trials "<<trials<<" propagation "<<propagation<<" nodes "<<branches<<" cap "<<capped<<endl;
 }
 cout<<"stats: ";for(auto [x,c]:stats)cout<<x<<":"<<c<<" ";cout<<endl;
 cout<<"total "<<trials<<" propagation "<<propagation<<" nodes "<<branches<<" cap "<<capped<<endl;
}
