#include <algorithm>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
#include <cstdlib>
using namespace std;
const int C=241160064;
int g(int z,int t){
 int p=1;
 for(int q:{37,73})while(t%q==0){p*=q;t/=q;}
 return gcd(t,z)*gcd(p,z-C);
}
// T mod t
int residue(int t){
 int p=1;
 for(int q:{37,73})while(t%q==0){p*=q;t/=q;}
 if(p==1)return 0;
 long long u=1,v=0,a=t,b=p;
 while(b){long long q=a/b;a-=q*b;u-=q*v;swap(a,b);swap(u,v);}
 assert(a==1);
 int z=t*(((-C*u)%p+p)%p);
 assert(0<=z&&z<p*t&&g(-z,p*t)==p*t);
 return z;
}
int main(int argc,char**argv){
 int B=atoi(argv[1]);
 assert(B>=128&&B<=10000000);
 vector<vector<int>> divs(2*B+1);
 for(int x=1;x<=B;x++)
  for(int i=residue(x);i<=2*B;i+=x)divs[i].push_back(x);
 vector<vector<pair<int,int>>> states(B+58);
 int count=0;
 for(int y=1;y<=B;y++){
  int r=B-(B-residue(y))%y;
  assert(B-y<r&&r<=B&&g(-r,y)==y);
  for(int x:divs[r+y])if(gcd(x,y)==1){
   states[B-r].emplace_back(x,y);count++;
  }
 }
 int fail=0,pass=0;
 for(int i=0;i<=B;i++){
  auto &v=states[i];
  sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
  for(auto [x,y]:v){
   int d=g(i-B,x+y);
   if(d>B)continue;
   if(i+d>B){
    int z=i-B+d; x=y; y=d;
    while(z<57){d=g(z,x+y);z+=d;x=y;y=d;}
    if(z==57&&x==2&&y==1){pass++;continue;}
    if(++fail<10)printf("bad %d %d %d\n",z,x,y);
   }else states[i+d].emplace_back(y,d);
  }
 }
 printf("%d candidates %d pass states %d fail states %d\n",B,count,pass,fail);
 assert(!fail);
 int x=1,y=1,c=3;
 for(int i=4;i<=104712801;i++){
  if(i==28)assert(x==2&&y==1&&c==57);
  if(i==104712801){assert(x==41&&y==32&&c==C);break;}
  assert(c<300000000&&x+y<=128&&gcd(x+y,37*73)==1);
  int d=gcd(c,x+y);x=y;y=d;c+=d;
 }
 for(int k:{73,1,74}){int d=g(c,x+y);assert(k==d);x=y;y=d;c+=d;}
}
