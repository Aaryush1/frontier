#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
using U = uint64_t;
U sq(U x) { return (__uint128_t)x*x%10000000000000000ULL; }
bool valid[10000];
int main(int argc,char** argv) {
 U n = argc>1?strtoull(argv[1],nullptr,10):100000000;
 if(n>10000000000ULL)return 2;
 for(int i=0;i<10000;i++) valid[i]=i%10&&i/10%10&&i/100%10&&i/1000;
 mpz_t z;mpz_init(z);
 U count=0,pass=0;
 char buf[512];
 for(U b=2;b<=n;b+=2){
  if(b%5==0)continue;
  count++;
  if(b>2){
   U a=sq(sq(b));
   U x=sq(sq(sq((__uint128_t)a*b%10000000000000000ULL)));
   if(!valid[x%10000]||!valid[x/10000%10000]||!valid[x/100000000%10000]||!valid[x/1000000000000ULL])continue;
  }
  pass++;
  mpz_ui_pow_ui(z,b,40);mpz_get_str(buf,10,z);
  if(!strchr(buf,'0'))printf("FOUND %lu %s\n",b,buf);
 }
 printf("n=%lu checked=%lu full=%lu\n",n,count,pass);
 mpz_clear(z);
}
