#include <bits/stdc++.h>
using namespace std;
vector<int> rows[8192],all,blocks;
int freq[8192],until_[8192],sol[30],best=716;
mt19937 gen(9913);
int rnd(int n){return gen()%n;}
void add(int b,int d){for(int t:rows[b])freq[t]+=d;}
void save(int miss){
 best=miss;cout<<miss<<" missing "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 ofstream o("closest.json");
 o<<"{\"blocks\":[";
 for(int i=0;i<29;i++){
  if(i)o<<",";
  o<<"[";int n=0;
  for(int p=0;p<13;p++)if(sol[i]>>p&1){if(n++)o<<",";o<<p+1;}
  o<<"]";
 }
 o<<"]}\n";
}
int main(){
 int f[30];for(int &x:f)cin>>x;
 for(int b=0;b<8192;b++){
  if(__builtin_popcount(b)==4)all.push_back(b);
  if(__builtin_popcount(b)!=7)continue;
  blocks.push_back(b);
  for(int t=b;t;t=(t-1)&b)if(__builtin_popcount(t)==4)rows[b].push_back(t);
 }
 for(int z=0;z<160;z++){
  shuffle(f,f+30,gen);shuffle(blocks.begin(),blocks.end(),gen);
  memset(freq,0,sizeof(freq));memset(until_,0,sizeof(until_));
  for(int i=0;i<29;i++)add(sol[i]=z%3?f[i]:blocks[i],1);
  for(int r=1;r<=50000;r++){
   int m[715],n=0;for(int t:all)if(!freq[t])m[n++]=t;
   if(n<best)save(n);
   if(!n)return 0;
   int t=m[rnd(n)],bestval=INT_MAX,num=0,h=-1,bnew=0;
   for(int i=0;i<29;i++){
    int b=sol[i],u=t&~b;
    if(u&(u-1))continue;
    add(b,-1);
    int loss=0;for(int x:rows[b])loss+=!freq[x];
    for(int j=b&~t;j;j&=j-1){
     int c=(b^(j&-j))|u;
     int v=loss;for(int x:rows[c])v-=!freq[x];
     if(v+n>=best&&until_[c]>r)continue;
     if(v<bestval){bestval=v;num=0;}
     if(v==bestval&&rnd(++num)==0){h=i;bnew=c;}
    }
    add(b,1);
   }
   if(h==-1||rnd(100)<2){
    h=rnd(29);bnew=sol[h];
    int j;do{j=rnd(13);}while(bnew>>j&1);
    int k;do{k=rnd(13);}while(!(bnew>>k&1));
    bnew^=(1<<j)|(1<<k);
   }
   until_[sol[h]]=r+5+rnd(15);
   add(sol[h],-1);add(sol[h]=bnew,1);
  }
  if(clock()>25*CLOCKS_PER_SEC)break;
 }
}
