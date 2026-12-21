#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <array>
using namespace std;
int n,top;
uint32_t table[120][4][256];
int np;
uint64_t seen,kept;
void visit(int i,uint32_t rows) {
 if(i<0) {
  seen++;
  for(int k=1;k<np;k++){
   uint32_t s=table[k][0][rows&255]|table[k][1][rows>>8&255]|table[k][2][rows>>16&255]|table[k][3][rows>>24];
   if(s<rows)return;
  }
  cout<<rows<<"\n";
  kept++;return;
 }
 visit(i-1,rows);
 for(uint32_t m=rows;m;m&=(m-1)) if(!(rows&(1u<<(i|__builtin_ctz(m)))))return;
 visit(i-1,rows|(1u<<i));
}
int main(int argc,char**argv){
 n=argc>1?atoi(argv[1]):5;top=(1<<n)-1;
 vector<int> p;
 for(int i=0;i<n;i++)p.push_back(i);
 do {
  for(int j=0;j<4;j++)for(int m=0;m<256;m++){
   uint32_t w=0;
   for(int i=0;i<8;i++)if(m>>i&1) {
    int s=0;for(int a=0;a<n;a++)if((8*j+i)>>a&1)s|=1<<p[a];
    w|=1u<<s;
   }
   table[np][j][m]=w;
  }
  np++;
 }while(next_permutation(p.begin(),p.end()));
 visit(top-1,1u<<top);
 cerr<<"all "<<seen<<" kept "<<kept<<"\n";
}
