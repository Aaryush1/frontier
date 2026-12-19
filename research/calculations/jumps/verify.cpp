#include <cassert>
#include <numeric>
#include <cstdio>
int main() {
  for (int seed=1;seed<=3;++seed) {
    int x=1,y=seed,c=0;
    while(c<57) {
      assert(x+y<=14);
      int d=std::gcd(c,x+y);
      x=y; y=d; c+=d;
    }
    assert(c==57 && x==2 && y==1);
  }
  int x=1,y=1,c=3;
  for (int i=4;i<104712801;++i) {
    if(i==28) assert(x==2 && y==1 && c==57);
    assert(c<300000000 && x+y<=128 && (x+y)%73!=0);
    int d=std::gcd(c,x+y);
    x=y; y=d; c+=d;
  }
  assert(x==41 && y==32 && c==241160064);
  assert(c%73==38);
  puts("OK");
}
