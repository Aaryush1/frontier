#include <bits/stdc++.h>
using namespace std;
constexpr int L=1780,P=5846,Q=(2*L+127)/64;
using V=uint64_t;
alignas(64) V f[8][Q],a[8][Q];int c[L],S[P];
void add(V*m,int i){m[i>>6]|=1ull<<(i&63);}
int count(int i,int t){
 int g=i>>6;int b=i%64;int k=0;
 auto u=a[t]+g;
 if(b)for (int j=0;j<(L+63)/64;j++)k+=__builtin_popcountll(((u[j]>>b)|(u[j+1]<<(64-b)))&f[t][j]);
 else for (int j=0;j<(L+63)/64;j++)k+=__builtin_popcountll(u[j]&f[t][j]);
 return k;
}
int main(){
 string s;int t=1;
 while(cin>>s)for(char v:s)S[t++]=v-'0';
 assert(t==P);
 for(int u=1;u<P;u++)if(P/gcd(P,u)>=L){
  int sizes[8]{};
  memset(f,0,sizeof(f));memset(a,0,sizeof(a));
  for(int i=1;i<L;i++){
   int d=S[u*i%P];
   c[i]=d;++sizes[d];add(f[d],i);add(a[d],L+i);add(a[d],L-i);
  }
  int score[8]{},base[8]{},peak[8]{};
  for(int i=1;i<L;i++){
   int m=1e6;
   for(int d=0;d<8;d++){
    // x and x−i or i−x in d; includes i/2. Add 2i separately.
    int v=count(L-i,d);
    if(d==c[i]){base[d]+=v;continue;}
    if(i*2<L&&c[2*i]==d)++v;
    m=min(m,v);
   }
   score[c[i]]+=m;
   peak[c[i]]=max(peak[c[i]],m);
  }
  for(int d=0;d<8;d++){
   int other=accumulate(base,base+8,0)-base[d];
   cout<<score[d]+other<<" "<<u<<" "<<d<<" "<<sizes[d]<<" "<<peak[d]<<" "<<other<<"\n";
  }
 }
}
