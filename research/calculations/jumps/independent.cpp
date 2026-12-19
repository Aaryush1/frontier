#include <cassert>
#include <numeric>
#include <cstdio>
int main(){
 long a=1,b=1,c=1;
 for(int n=2;n<=104712801;++n){
  if(n==28)assert(a==54 && b==56 && c==57);
  if(n==104712801){
   assert(c==241160064 && b-a==41 && c-b==32);
   printf("n=%d a=%ld b=%ld c=%ld residual=%ld\n",n,a,b,c,(73-c%73)%73);
   break;
  }
  if(n>=28)assert((c-a)%73 && c-a<=128);
  long d=std::gcd(a,c); a=b;b=c;c+=d;
 }
}
