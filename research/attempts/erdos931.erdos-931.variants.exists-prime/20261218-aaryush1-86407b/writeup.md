# Erdős 931, existence of an intervening prime

**Reduction.** Suppose the products have equal prime supports but [n₁,n₂] has no prime. Since n₂ ≥ n₁ + 3, n₁ must exceed 2. Let p be the preceding prime and q the first prime after n₂. The entire second interval ends before q. Otherwise q divides its product and cannot divide the first product whose positive terms are all less than q. Thus both blocks are in [p+2,q−1]. For each prime factor of either block there is a multiple in each block. The two multiples are distinct and at distance at most m = q−p−3. The factor therefore cannot exceed m. A counterexample requires *two disjoint triples* in this interval, each with all prime factors at most m. The equality of supports imposes this restriction regardless of how long the two blocks are.

**Finite test.** Save the code below as `gap.cpp` and run `g++ -std=c++17 -O3 gap.cpp -o gap && ./gap`. The sieve visits increasing primes, overwriting multiples with the latest prime divisor. At prime q, all entries below q already give their exact greatest prime factors. It checks consecutive prime gaps until q exceeds 100,000,000, covering every hypothetical counterexample with n₁ ≤ 100,000,000 even if n₂ is larger. There is not even one eligible triple. The closest triple in gaps of capacity at least six starts at 1330, with largest prime factor 37 versus allowed 31. The output follows the code.



```cpp
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
int main(int argc,char**argv){
 int target=argc>1?stoi(argv[1]):100000000;
 const int N=target+4096;
 vector<int> g(N+1);
 long long gaps=0,single=0,pairs=0,tests=0,hits=0;
 int minpf=10000000,minm=1,x0=0; int prev=2, widest=0, last=0;
 vector<int> idx(257,-1); int next=0;
 // g stores the greatest prime divisor. Remove factors until none remain.
 auto support = [&](int v) {
    uint64_t mask=0;
    while (v>1) {
       int p=g[v];
       assert(p>=2 && p<=256 && idx[p]>=0 && idx[p]<64);
       mask |= uint64_t(1)<<idx[p];
       v/=p;
    }
    return mask;
 };
 for(int q=2;q<=N;++q) if(!g[q]){
    if(q<=256)idx[q]=next++;
    for(int x=q;x<=N;x+=q)g[x]=q;
    if(q==17) {
       assert((support(5)|support(6)|support(7)) ==
              (support(14)|support(15)|support(16)));
    }
    if(q==2)continue;
    ++gaps;
    int m=q-prev-3;
    assert(m<=256 && next<64);
    widest=max(widest,q-prev);
    vector<int> start;
    for(int x=prev+2;x+2<q;x++){
       int pf=max({g[x],g[x+1],g[x+2]});
       if(m>=6 && 1LL*pf*minm<1LL*minpf*m){minpf=pf;minm=m;x0=x;}
       if(g[x]<=m&&g[x+1]<=m&&g[x+2]<=m)start.push_back(x);
    }
    if(!start.empty()){++single;last=prev;}
    if(!start.empty()&&start.back()>=start.front()+3){
      ++pairs;
      for(int l:start)for(int r:start)if(r>=l+3 && l<=target+1){
        uint64_t left=0;
        for(int i=l;i<r&&g[i]<=m;i++){
          left|=support(i);
          if(i<l+2)continue;
          uint64_t right=0;
          for(int j=r;j<q&&j-r<=i-l&&g[j]<=m;j++){
            right|=support(j);
            if(j<r+2) continue;
            ++tests;
            if(left==right){++hits;cout<<"hit "<<l-1<<" "<<r-1<<" "<<i-l+1<<" "<<j-r+1<<"\n";}
          }
        }
      }
    }
    prev=q;
    if(q>target)break;
 }
 assert(prev>target);
 cout<<"smallest triple ratio for m>=6 "<<minpf<<"/"<<minm<<" at "<<x0<<"\n";
 cout<<"target "<<target<<" final prime "<<prev<<" gaps "<<gaps<<" max gap "<<widest
     <<" with smooth triple "<<single<<" last such gap starts "<<last<<" with disjoint smooth triples "<<pairs
     <<" support checks "<<tests<<" counterexamples "<<hits<<"\n";
}
```


```text
smallest triple ratio for m>=6 37/31 at 1330
target 100000000 final prime 100000007 gaps 5761455 max gap 220 with smooth triple 0 last such gap starts 0 with disjoint smooth triples 0 support checks 0 counterexamples 0
```

## Possible extension

For a larger test, stream consecutive primes by segmented Eratosthenes. Assign each gap to the segment containing its left prime and include the first following prime across the boundary. Set A = p+2 and B = q−1. Skip intervals shorter than six. For each prime r ≤ B−A with at least two multiples in [A,B], strip all powers of r from those multiples and record r in sparse support lists. Only terms with residual 1 can survive. This avoids a full-size array of greatest factors and hardcoded limits on gap or mask width.

For a proposed cut c, every left term x needs, for each r dividing x, a multiple of r in [c+1,B]. The first such multiple is r times the ceiling of (c+1)/r. Apply the symmetric test to the right side using [A,c]. Repeatedly delete terms whose prime factors lack any surviving match across the cut, then delete maximal runs shorter than three on each side. These operations preserve both valid blocks by induction. Enumerate all admissible subintervals of the surviving runs and compare complete supports. Two blocks may occupy parts of one originally contiguous run.
