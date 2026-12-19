// Search A261876 on n = 7 mod 8. Arguments: limit, first case, last case, inclusive (0..7).
// Here case 0 is conjecture 1 after cycling x,y,z. Cases 1..7 follow conjecture 3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <numeric>
#include <vector>
#include <ctime>
using namespace std;
using I=long long;
int root(I n) {
 int t=sqrt((double)n);
 while(I(t)*t>n)--t;
 while(I(t+1)*(t+1)<=n)++t;
 return t;
}
int main(int argc,char**argv){
 int M=argc>1?atoi(argv[1]):1000000, fst=argc>2?atoi(argv[2]):0,lst=argc>3?atoi(argv[3]):7;
 const int C[][3]={{7,9,5},{1,8,20},{3,5,15},{6,14,4},{7,29,5},{18,38,18},{39,81,51},{42,98,14}};
 vector<int> sf(root(M)+1);
 for(int i=1;i<(int)sf.size();i++){
  if(!sf[i])for(int j=1;I(i)*j*j<(I)sf.size();j++)sf[i*j*j]=i;
 }
 vector<int> ws[2];
 for(int w=1;I(w)*w<=M;++w)if(w%4)ws[w%2].push_back(w*w);
 for(int i=fst;i<=lst;i++){
  clock_t start=clock();I count=0,total=0;
  vector<int> ways((M+1)/8);
  auto [a,b,c]=C[i];
  for(int x=1;x*x<M;x++)if(x%4)for(int y=1;x*x+y*y<M;y++)if(y%4&&(x%2||y%2)){
   int l=x*x+y*y;
   int g=gcd(sf[x],sf[y]);
   I r=I(sf[x]/g)*(sf[y]/g);
   I D=I(a)*x*x+I(b)*y*y;
   int u=root(D/r)+1, v=root((D+I(c)*(M-l))/r);
   // z,w are both odd when l=5 mod 8. Otherwise exactly one has square 4 mod 8.
   for(int k=u;k<=v;++k){
    I h=r*k*k-D;
    if(h%c)continue;
    int z2=h/c,s=l+z2;
    if((s%8!=3&&s%8!=6))continue;
    int z=root(z2);
    if(z*z!=z2)continue;
    ++count;
    for(int w2:ws[s%8==6]){
     if(s+w2>M)break;
     ++total;++ways[(s+w2)/8];
    }
   }
  }
  int hist[10]={}, mins[10]={},maxs[10]={};
  for(int h=0;h<(int)ways.size();h++){
   int j=min(9,ways[h]);
   if(!hist[j])mins[j]=8*h+7;
   hist[j]++;maxs[j]=8*h+7;
   if(!ways[h])cout<<"zero "<<i<<" "<<(8*h+7)<<endl;
  }
  cout<<M<<" "<<i<<" time="<<(double)(clock()-start)/CLOCKS_PER_SEC<<" xyz="<<count<<" xyzw="<<total;
  for(int j=0;j<9;j++)if(hist[j])cout<<" ["<<j<<":"<<hist[j]<<"@"<<mins[j]<<".."<<maxs[j]<<"]";
  cout<<endl;
 }
}
