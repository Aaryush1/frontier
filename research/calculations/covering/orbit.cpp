#include <bits/stdc++.h>
using namespace std;
int G[4][30];
int A[30],cov[8192],score[8192],freq[36],missing;
vector<int> below[8192],above[8192],B;
int W[8192],U[715],N,weight[36];
long long roots,visits,branches;
int selected,added[30];
void change(int b,int d) {
 for(int t:below[b]){
   if((cov[t]+=d)!=(d==1))continue;
   missing-=d;
   if(d==-1){W[t]=N;U[N++]=t;}
   else{int u=U[--N]; U[W[t]]=u; W[u]=W[t];}
   for(int j:above[t]){
     --freq[score[j]]; score[j]-=d;++freq[score[j]];
   }
 }
}
void repair(int k){
 visits++;
 if(!missing){
  cout<<"Found: ";for(int i=0;i<30;i++)if(!(selected>>i&1))cout<<A[i]<<" ";
  for(int i=k+1;i<__builtin_popcount(selected);i++)cout<<added[i]<<" ";
  cout<<endl;exit(0);
 }
 if(!k)return;
 int need=missing;
 for(int s=35,r=k;s&&r;s--){
   int take=min(r,freq[s]); need-=s*take; r-=take;
 }
 if(need>0)return;
 int rem=k*1000000;
 for(int i=0;i<N;i++){
   int mx=0;for(int j:above[U[i]])mx=max(mx,score[j]);
   rem-=weight[mx];if(rem<0)return;
 }
 branches++;
 int low=(missing+k-1)/k;
 for(int j:B)if(score[j]>=low){
  added[k]=j;change(j,1);repair(k-1);change(j,-1);
 }
}
void rec(int i,int r,int k){
 if(!r){
  for(auto &g:G){
    int img=0;
    for(int w=selected;w;w&=w-1)img|=1<<g[__builtin_ctz(w)];
    if(img<selected)return;
  }
  roots++;change(A[i-1],-1);repair(k);change(A[i-1],1);return;
 }
 for(;i<=30-r;i++){
  selected|=1<<i;
  if(r>1)change(A[i],-1);
  rec(i+1,r-1,k);
  if(r>1)change(A[i],1);
  selected^=1<<i;
 }
}
int main(int argc,char**argv){
 for(int i=1;i<=35;i++)weight[i]=1000000/i;
 for(int &b:A)if(!(cin>>b))return 2;
 for(auto &g:G)for(int &v:g)if(!(cin>>v))return 2;
 for(int j=0;j<8192;j++)if(__builtin_popcount(j)==7){
  bool out=find(A,A+30,j)==A+30;
  if(out)B.push_back(j);
  for(int t=j;t;t=(t-1)&j)if(__builtin_popcount(t)==4){
    below[j].push_back(t);
    if(out)above[t].push_back(j);else cov[t]++;
  }
 }
 freq[0]=B.size();
 for(int r=atoi(argv[1]);r<=atoi(argv[2]);r++){
  roots=visits=branches=0;rec(0,r,r-1);
  cout<<r<<" deletions "<<roots<<" visited "<<visits<<" branched "<<branches<<" cumulative CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
}
