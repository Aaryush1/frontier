// Search for the odd part m of a counterexample to A245212.
// g++ -O3 -std=c++17 search.cpp -lgmpxx -lgmp -o search
// ./search r maxsum amin amax [maxprime=1000000] [maxe=maxsum] [minsum=r]
// All arithmetic exact. The prime cap applies only to the first r-1 odd primes.
// Any omitted intervals are printed to stderr. Only the final primality flag uses
// probable primality beyond the sieve limit; hits are emitted even if composite.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <ctime>
#include <cstdlib>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
int r,maxsum,amin,amax,maxe,minsum;
U cap;
vector<U> primes;
vector<bool> prime;
int a, expn[20], E, h;
U L[20],Q[20], pfx[20];
long long patterns,nodes,last,candidates,hits,cuts;
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
int v2(U x){return __builtin_ctzl(x);}
struct Local{Z M,F,S;};
Local local(const Z &p,int e){
  Local t={1,1,1};
  for(int k=1;k<=e;k++){
    t.M*=p; t.F+=t.M*(k+1); t.S+=t.M;
  }
  t.M*=e+1;return t;
}
void printpath(ostream& out,int idx){
  out<<" a="<<a<<" m=";
  for(int j=0;j<r;j++){
    if(j<idx) out<<pfx[j]; else out<<char('p'+j);
    out<<'^'<<expn[j]<<(j==r-1?"":" * ");
  }
}
int oddtail[20];
// If E<h then W must equal E, if E>h then W must equal h;
// if E=h then W must be at least h.
bool parity_ok(int w,int next){
  if(E!=h && w>min(E,h))return false;
  if(!oddtail[next] && w<min(E,h))return false;
  return true;
}
void dfs(int i,const Z &A,const Z &C,const Z &D,int w,U lo){
  nodes++;
  const int e=expn[i],k=r-i;
  const U l=L[i];
  const Z K=(A-C)*l-D;
  if(K<=0)return;
  const Z H=C*(l-L[i+1])+D;
  if(k==1){
    last++;
    if(H<=K*lo)return;
    Z q;
    if(e==1){
      if(!mpz_divisible_p(H.get_mpz_t(),K.get_mpz_t()))return;
      mpz_divexact(q.get_mpz_t(),H.get_mpz_t(),K.get_mpz_t());
    }else{
      mpz_cdiv_q(q.get_mpz_t(),H.get_mpz_t(),K.get_mpz_t());
      if(mpz_even_p(q.get_mpz_t()))return;
      const Z J=C+D;
      if(!mpz_divisible_p(J.get_mpz_t(),q.get_mpz_t()))return;
    }
    if(mpz_even_p(q.get_mpz_t()))return;
    candidates++;
    Local t=local(q,e);
    if(C*t.F+D*t.S==A*t.M){
      hits++;
      cout<<"HIT"; printpath(cout,i);
      cout<<" q="<<q<<" prime="<<mpz_probab_prime_p(q.get_mpz_t(),40)<<endl;
    }
    return;
  }
  // q_1 > H/K. Since f(p^e) <= (1-e/((e+1)p))^-1 and
  // (e+1)s(p^e) <= (1-1/p)^-1, we have q_1 <= k+(C Q+D k)/K.
  const Z high=k+(C*Q[i]+D*k)/K;
  if(high<=lo)return;
  const Z low=H/K;
  if(high>cap){
    cuts++;
    if(cuts<2000){
      cerr<<"CAP";printpath(cerr,i);cerr<<" i="<<i<<" lo="<<lo<<" low="<<low<<" high="<<high<<endl;
    }
  }
  if(low>=cap)return;
  U lim=min(cap,high.get_ui());
  if(high>cap)lim=cap;
  U start=max(lo,low.get_ui());
  auto it=upper_bound(primes.begin(),primes.end(),start);
  for(;it!=primes.end()&&*it<=lim;it++){
    U p=*it;
    int nw=w+((e&1)?v2(p+1)-1:0);
    if(!parity_ok(nw,i+1))continue;
    pfx[i]=p;
    auto t=local(Z(p),e);
    dfs(i+1,A*t.M,C*t.F,D*t.S,nw,p);
  }
}
void pattern(int i,int left,int Enow){
 if(i==r){
   if(left||Enow<0)return;
   E=Enow;
   L[r]=1; Q[r]=0; oddtail[r]=0;
   for(int j=r-1;j>=0;j--){
     L[j]=(expn[j]+1)*L[j+1];
     Q[j]=(expn[j]+1)*Q[j+1]+expn[j]*L[j+1];
     oddtail[j]=oddtail[j+1]+(expn[j]&1);
   }
   if(!oddtail[0]){
     if(E!=0)return;
     int ell=60;U prod=1;
     for(int j=0;j<r;j++){
       ell=min(ell,v2(expn[j]));prod*=1+expn[j]/2;
     }
     if(ell<2 || (prod-1)%(1UL<<(ell+1)))return;
   }
   patterns++;
   Z d=(Z(1)<<(a+1))-1,c=a*(d+1)+1;
   dfs(0,c+d,c,d,0,1);
   return;
 }
 for(int e=max(1,left-(r-1-i)*maxe);e<=maxe&&e<=left-r+1+i;e++){
   expn[i]=e;pattern(i+1,left-e,Enow+v2(e+2)-1);
 }
}
int main(int argc,char**argv){
  if(argc<5)return 1;
  r=atoi(argv[1]);maxsum=atoi(argv[2]);amin=atoi(argv[3]);amax=atoi(argv[4]);
  cap=argc>5?atol(argv[5]):1000000;maxe=argc>6?atoi(argv[6]):maxsum;minsum=argc>7?atoi(argv[7]):r;
  assert(r>=2&&r<=12&&maxsum<=100&&cap<=50000000);
  prime.assign(cap+1,true);prime[0]=prime[1]=false;
  for(U p=2;p<=cap;p++){
    if(!prime[p])continue;
    if(p>2)primes.push_back(p);
    for(U j=p*p;j<=cap;j+=p)prime[j]=false;
  }
  cout<<"r="<<r<<" sum="<<minsum<<".."<<maxsum<<" a="<<amin<<".."<<amax<<" cap="<<cap<<" maxe="<<maxe<<endl;
  for(a=amin;a<=amax;a++){
    h=a+1+v2(a+1);
    for(int t=minsum;t<=maxsum;t++)pattern(0,t,0);
    cout<<"a="<<a<<" sec="<<elapsed()<<" cum_patterns="<<patterns<<" nodes="<<nodes<<" last="<<last<<" candidates="<<candidates<<" hits="<<hits<<" cuts="<<cuts<<endl;
  }
}
