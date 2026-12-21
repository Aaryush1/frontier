// Complete enumeration on at most five active elements.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using Mask=uint32_t;
long long pw[33];
struct Run {
 int n, m;
 Mask col[5]{};
 struct Triple { int x,y,z;Mask a,b,c,d,e,g,h,w; };
 array<Triple,10> T;
 int t=0;
 long long families=0, locals=0, lowpair=0, cov=0, lowcover=0, noforkcov=0;
 Run(int n):n(n),m(1<<n) {
   for(int i=0;i<n;++i)for(int x=0;x<m;++x)if((x>>i)&1) col[i]|=1u<<x;
   for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
     Mask a=col[i], b=col[j], c=col[k];
     T[t++]={i,j,k,a&~b&~c,b&~c&~a,c&~a&~b,a&b&~c,a&c&~b,b&c&~a,a&b&c,~(a|b|c|1u)};
   }
 }
 void check(Mask F) {
    if(!(F>>(m-1)))return;
    ++families;
    int mF=popcount(F),hi=0,second=0;
    for(int i=0;i<n;++i){
       int d=popcount(F&col[i]);
       if(d>hi){second=hi;hi=d;}
       else if(d>second)second=d;
    }
    if(hi+second<mF)++lowpair;
    bool local=true;
    long long best=INT64_MAX;
    for(int u=0;u<t;++u){
       auto q=T[u];
       auto A=F&q.a,B=F&q.b,C=F&q.c;
       if(F&q.w){
          if(A&&B&&C)local=false;
       } else best=min(best,pw[popcount(A)]+pw[popcount(B)]+pw[popcount(C)]);
    }
    if(local){++locals;assert(hi+second>=mF);}
    if(best==INT64_MAX)return;
    ++cov;
    if(local)++noforkcov;
    for(int u=0;u<t;++u){
       auto q=T[u];
       if(F&q.w)continue;
       int a=popcount(F&q.a),b=popcount(F&q.b),c=popcount(F&q.c);
       int d=popcount(F&q.d),e=popcount(F&q.e),g=popcount(F&q.g),h=popcount(F&q.h);
       if(best!=pw[a]+pw[b]+pw[c]||a<g+h||b<e+h||c<d+h)continue;
       ++lowcover;
       assert(!local);
    }
 }
 void gen(int x,Mask F){
   while(x<m && (F>>x&1))++x;
   if(x==m){check(F);return;}
   gen(x+1,F);
   Mask U=F;
   for(Mask A=F;A;A&=A-1) U|=Mask(1)<<(countr_zero(A)|x);
   gen(x+1,U);
 }
 void run(){
   gen(1,1u);
   cout<<n<<" "<<families<<" "<<locals<<" "<<lowpair<<" "<<cov<<" "<<noforkcov<<" "<<lowcover<<'\n';
 }
};
int main(){
 pw[0]=1;for(int d=1;d<33;++d)pw[d]=3*pw[d-1];
 cout<<"n families no_anchor_cube low_pair triple_cover no_anchor_with_cover low_min_cover\n";
 for(int n=2;n<=5;++n)Run(n).run();
}
