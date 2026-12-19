// Exhaust the nonnegative four-square representations of a single number.
// No modular sieve, parity filter, factorization or sorting is used.
#include <cstdint>
#include <cmath>
#include <vector>
#include <iostream>
using I = std::int64_t;
struct Cell{int z,w,next;};
int main(int argc,char **argv){
 if(argc!=5)return 1;
 int n=std::stoi(argv[1]),a=std::stoi(argv[2]),b=std::stoi(argv[3]),c=std::stoi(argv[4]);
 if(n<=0||n>100000000||a<0||a>100||b<0||b>100||c<0||c>100)return 1;
 std::vector<int> head(n+1,-1);
 std::vector<Cell> cells;
 for(int z=0;z*z<=n;++z){
  for(int w=0;w*w<=n-z*z;++w){
   int q=n-z*z-w*w;
   cells.push_back({z,w,head[q]});head[q]=int(cells.size())-1;
  }
 }
 I count=0,hits=0;
 for(int x=0;x*x<=n;++x)for(int y=0;y*y<=n-x*x;++y)
  for(int i=head[x*x+y*y];i!=-1;i=cells[i].next){
   ++count;
   auto [z,w,t]=cells[i];
   I v=I(x)*y*(I(a)*x*x+I(b)*y*y+I(c)*z*z);
   I r=std::sqrt((double)v);
   while(r*r>v)--r;
   while((r+1)*(r+1)<=v)++r;
   if(r*r==v){++hits;std::cout<<"hit "<<x<<" "<<y<<" "<<z<<" "<<w<<" "<<r<<"\n";}
  }
 std::cout<<n<<" ("<<a<<","<<b<<","<<c<<") "<<count<<" representations, "<<hits<<" successes.\n";
 return hits!=0;
}
