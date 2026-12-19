// g++ -O3 -std=c++17 fast.cpp -o fast
// ./fast bits [min_odd_support=4] [max_odd_support=39] [cap=10000000] [a_min=0] [a_max=bits]
#include <string>
#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <ctime>
#include <cstdlib>
using namespace std;

using U=unsigned long;
using Wide=unsigned __int128;
using Z=Wide;
inline Wide mul(Wide a,Wide b){
  Wide c;
  if(__builtin_mul_overflow(a,b,&c))abort();
  return c;
}
inline Wide add(Wide a,Wide b){
  Wide c;
  if(__builtin_add_overflow(a,b,&c))abort();
  return c;
}
inline U narrow(Wide a){
  if(a>(Wide)~0UL)abort();
  return U(a);
}
ostream& operator<<(ostream &out,Wide a){
  if(a>9)out<<Wide(a/10);
  return out<<unsigned(a%10);
}
int bits,tailSum[40];
Wide startBudget;
bool enough(Wide p,int e,Wide budget) {
  Wide z=1;
  for(int j=0;j<e;j++){
    if(__builtin_mul_overflow(z,(Wide)p,&z)||z>budget)return false;
  }
  return true;
}
int r,maxsum,amin,amax,maxe,minsum;
U cap;
vector<U> primes;
vector<bool> prime;
int a, expn[40], E, h;
U L[40],Q[40], pfx[40];
long long patterns,nodes,last,candidates,hits,cuts;
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
int v2(U x){return __builtin_ctzl(x);}
struct Local{Z M,F,S;};
Local local(const Z &p,int e){
  Local t={1,1,1};
  for(int k=1;k<=e;k++){
    t.M=mul(t.M,p); t.F=add(t.F,mul(t.M,k+1)); t.S=add(t.S,t.M);
  }
  t.M=mul(t.M,e+1);return t;
}
void printpath(ostream& out,int idx){
  out<<" a="<<a<<" m=";
  for(int j=0;j<r;j++){
    if(j<idx) out<<pfx[j]; else out<<char('p'+j);
    out<<'^'<<expn[j]<<(j==r-1?"":" * ");
  }
}
int oddtail[40];
// If E<h then W must equal E, if E>h then W must equal h;
// if E=h then W must be at least h.
bool parity_ok(int w,int next){
  if(E!=h && w>min(E,h))return false;
  if(!oddtail[next] && w<min(E,h))return false;
  return true;
}
void dfs(int i,const Z &A,const Z &C,const Z &D,int w,U lo,Wide budget){
  nodes++;
  const int e=expn[i],k=r-i;
  const U l=L[i];
  if(A<=C || mul(A-C,l)<=D)return;
  const Z K=mul(A-C,l)-D;

  const Z H=add(mul(C,l-L[i+1]),D);
  if(k==1){
    last++;
    Z q=H/K;
    if(H%K){
      if(e==1)return;
      q=add(q,1);
    }
    if(q<=lo||!(q&1))return;
    if(e>1&&add(C,D)%q)return;
    if(!enough(q,e,budget))return;
    candidates++;
    Local t=local(q,e);
    if(add(mul(C,t.F),mul(D,t.S))==mul(A,t.M)){
      hits++;
      cout<<"HIT"; printpath(cout,i);
      cout<<" q="<<q<<endl;
    }
    return;
  }
  // q_1 > H/K. Since f(p^e) <= (1-e/((e+1)p))^-1 and
  // (e+1)s(p^e) <= (1-1/p)^-1, we have q_1 <= k+(C Q+D k)/K.
  const Z high=add(k,add(mul(C,Q[i]),mul(D,k))/K);
  if(high<=lo)return;
  const Z low=H/K;
  if(high>cap && enough(cap+1, tailSum[i], budget)){
    cuts++;
    if(cuts<2000){
      cerr<<"CAP";printpath(cerr,i);cerr<<" i="<<i<<" lo="<<lo<<" low="<<low<<" high="<<high<<endl;
    }
  }
  if(low>=cap)return;
  U lim=U(min(Z(cap),high));
  if(high>cap)lim=cap;
  U start=max(lo,U(low));
  auto it=upper_bound(primes.begin(),primes.end(),start);
  for(;it!=primes.end()&&*it<=lim;it++){
    U p=*it;
    if(!enough(p,tailSum[i],budget))break;
    int nw=w+((e&1)?v2(p+1)-1:0);
    if(!parity_ok(nw,i+1))continue;
    pfx[i]=p;
    auto t=local(Z(p),e);
    Wide powe=1;
    for(int j=0;j<e;j++)powe*=p;
    dfs(i+1,mul(A,t.M),mul(C,t.F),mul(D,t.S),nw,p,budget/powe);
  }
}
void pattern(int i,int Enow,Wide budget,U lo,U ll,U qq){
 if(i==r){
   if(Enow<0)return;
   E=Enow;
   L[r]=1; Q[r]=0; oddtail[r]=0; tailSum[r]=0;
   for(int j=r-1;j>=0;j--){
     L[j]=narrow(mul(expn[j]+1,L[j+1]));
     Q[j]=narrow(add(mul(expn[j]+1,Q[j+1]),mul(expn[j],L[j+1])));
     oddtail[j]=oddtail[j+1]+(expn[j]&1);tailSum[j]=tailSum[j+1]+expn[j];
   }
   if(!oddtail[0]){
     if(E!=0)return;
     int ell=60;U prod=1;
     for(int j=0;j<r;j++){
       ell=min(ell,v2(expn[j]));prod=narrow(mul(prod,1+expn[j]/2));
     }
     if(ell<2 || (prod-1)%(1UL<<(ell+1)))return;
   }
   patterns++;
   Z d=(Z(1)<<(a+1))-1,c=a*(d+1)+1;
   dfs(0,c+d,c,d,0,1,startBudget);
   return;
 }
 // The next prime p_i exceeds a sum_{j<=i} e_j/(e_j+1).
 // Since this bound grows with e_i, we can stop once the next pattern
 // exceeds the residual budget using the smallest legal primes so far.
 for(U e=1;;e++){
   const U l2=narrow(mul(ll,e+1)),q2=narrow(add(mul(qq,e+1),mul(ll,e)));
   assert((Wide)a*q2<((Wide)1<<64));
   const U lb=max(lo,a*q2/l2);
   auto ptr=upper_bound(primes.begin(),primes.end(),lb);
   assert(ptr!=primes.end());
   U next=*ptr;
   if(!enough(next,e+r-i-1,budget))break;
   int E2=Enow+v2(e+2)-1;
   int more=r-i-1;
   // An exponent e contributes v_2(e+2)-1 <= 2(e-1)-1.
   int extra=max(0,(more-E2+1)/2);
   if(!enough(next,e+more+extra,budget))continue;
   Wide power=1;
   for(U k=0;k<e;k++)power*=next;
   expn[i]=e;pattern(i+1,E2,budget/power,next,l2,q2);
 }
}
int main(int argc,char**argv){
  if(argc<2)return 1;
  bits=atoi(argv[1]);
  assert(bits>=1 && bits<=96);
  int rmin=argc>2?atoi(argv[2]):4;
  int rmax=argc>3?atoi(argv[3]):39;
  cap=argc>4?atol(argv[4]):10000000;
  amin=argc>5?atoi(argv[5]):0;
  amax=argc>6?atoi(argv[6]):bits;
  assert(rmax<=39 && cap<=50000000 && cap>=10000 && amax<=bits);
  prime.assign(cap+1,true);prime[0]=prime[1]=false;
  for(U p=2;p<=cap;p++){
    if(!prime[p])continue;
    if(p>2)primes.push_back(p);
    for(U j=p*p;j<=cap;j+=p)prime[j]=false;
  }
  cout<<"bits="<<bits<<" r="<<rmin<<".."<<rmax<<" a="<<amin<<".."<<amax<<" cap="<<cap<<endl;
  Wide lowProd=1;
  for(r=1;r<=rmax;r++){
    if(lowProd>(((Wide)1<<bits)/primes[r-1])){cout<<"Remaining support impossible from odd primorial."<<endl;break;}
    lowProd*=primes[r-1];
    if(r<rmin)continue;
    for(a=amin;a<=amax;a++){
      h=a+1+v2(a+1);
      startBudget=(Wide)1<<(bits-a);
      if(startBudget<lowProd)break;
      pattern(0,0,startBudget,1,1,0);
      if(a%5==0)cout<<"r="<<r<<" a="<<a<<" sec="<<elapsed()<<" cum_patterns="<<patterns<<" nodes="<<nodes<<" last="<<last<<" candidates="<<candidates<<" hits="<<hits<<" cuts="<<cuts<<endl;
    }
    cout<<"r="<<r<<" done sec="<<elapsed()<<" cum_patterns="<<patterns<<" nodes="<<nodes<<" last="<<last<<" candidates="<<candidates<<" hits="<<hits<<" cuts="<<cuts<<endl;
  }
}
