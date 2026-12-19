// Simultaneous local optimization of the parity-lift difference coloring and
// its six-color ordinary prefix. See search.py for the mathematical reduction.
#include<bits/stdc++.h>
using namespace std;
const int M=444,L=890,N=M+L;
struct Pair {uint16_t a,b;};
array<vector<Pair>,N> edges;
vector<array<int,3>> triples;
void insert(int a,int b,int c){
 triples.push_back({a,b,c});
 if(a==b){
  edges[a].push_back({uint16_t(c),uint16_t(c)});
  edges[c].push_back({uint16_t(a),uint16_t(a)});
 }else{
  edges[a].push_back({uint16_t(b),uint16_t(c)});
  edges[b].push_back({uint16_t(c),uint16_t(a)});
  edges[c].push_back({uint16_t(a),uint16_t(b)});
 }
}
using V=array<int,N>;
V C,base,best;
int cost[N][6],penalty[N][6],tabu[N][6],score,record=INT_MAX,epoch;
mt19937 rng(601781);
int pick(int m){return (uint64_t(rng())*m)>>32;}
void start(V v){
 memset(cost,0,sizeof(cost));memset(tabu,0,sizeof(tabu));memset(penalty,0,sizeof(penalty));
 C=v;epoch=0;score=0;
 for(int i=0;i<N;i++)for(auto [a,b]:edges[i])if(C[a]==C[b])cost[i][C[a]]++;
 for(auto [a,b,c]:triples)score+=C[a]==C[b]&&C[a]==C[c];
}
void shift(int i,int t,int tenure){
 int u=C[i];if(t==u)return;
 score+=cost[i][t]-cost[i][u];
 for(auto [a,b]:edges[i]){
  if(a==b){
   cost[a][u]--; cost[a][t]++;
  }else{
   if(C[a]==u)cost[b][u]--;
   if(C[b]==u)cost[a][u]--;
   if(C[a]==t)cost[b][t]++;
   if(C[b]==t)cost[a][t]++;
  }
 }
 C[i]=t;tabu[i][u]=epoch+tenure;
}
void check(int r){
 if(score>=record)return;
 record=score;best=C;
 int bad=0,first=0;
 for(auto [a,b,c]:triples)if(C[a]==C[b]&&C[a]==C[c]){bad++;if(c<M) first++;}
 assert(bad==score);
 cout<<"record "<<score<<" base "<<first<<" restart "<<r<<" iteration "<<epoch<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
 ofstream out("near.txt");for(int x:C)out<<x;out<<endl;
 if(score)return;
 int col[1780];
 for(int x=1;x<=1779;x++){
  if(x%4==2)col[x]=6;
  else if(x%4==0)col[x]=C[x/4-1];
  else col[x]=C[M+445+(x%4==1?(x-1)/4:-(x+1)/4)];
 }
 for(int i=1;i<=1779;i++)for(int j=i;i+j<=1779;j++)assert(col[i]!=col[j]||col[i]!=col[i+j]);
 ofstream ans("winner.json");
 ans<<"{\"colors\":[";for(int i=1;i<=1779;i++)ans<<(i==1?"":",")<<col[i]; ans<<"]}"<<endl;
 cout<<"FOUND"<<endl;exit(0);
}
void shake(int k,int maxcost){
 for(int z=0;z<k*10&&k;z++){
  int i=pick(N),j=pick(6);if(C[i]==j||cost[i][j]-cost[i][C[i]]>maxcost)continue;
  shift(i,j,1);k--;
 }
}
void run(int r,int steps){
 check(r);
 int x[N],mode=pick(8),temperature=1+pick(100),tenure=1+pick(20),local=score,from=0;
 for(epoch=1;epoch<=steps;epoch++){
  int n=0;
  for(int i=0;i<N;i++)if(cost[i][C[i]])x[n++]=i;
  assert(n);
  if(epoch-from>=450){shake(15,8);from=epoch;}
  int count=(mode&1)?n:1+pick(min(n,5)),i0=-1,t0=-1,objective=INT_MAX;
  for(int h=0;h<count;h++){
   int i=x[count==n?h:pick(n)];
   for(int t=0;t<6;t++)if(C[i]!=t){
    int d=cost[i][t]-cost[i][C[i]];
    int v=d*24+pick(temperature);
    if(mode&2)v+=penalty[i][t]-penalty[i][C[i]];
    if(tabu[i][t]>epoch&&score+d>=local)v+=500;
    if(v<objective)objective=v,i0=i,t0=t;
   }
  }
  assert(i0>=0&&t0>=0);
  if((mode&2)&&(epoch&7)==0)for(int h=0;h<n;h++)penalty[x[h]][C[x[h]]]+=8;
  if((epoch&511)==0)for(auto &row:penalty)for(int &x:row)x=x*2/3;
  shift(i0,t0,pick(tenure)+1);
  if(score<local){local=score;from=epoch;}
  if(mode&4&&pick(30)==0)shake(1,3);
  check(r);
 }
}
int main(int argc,char**argv){
 for(int i=1;i<=M;i++)for(int j=i;i+j<=M;j++)insert(i-1,j-1,i+j-1);
 for(int d=1;d<=M;d++)for(int i=M;i+d<N;i++)insert(d-1,i,i+d);
 vector<string> seeds;
 for(auto f:{"../Ese545.txt","../base.json","../template/6-lower-538.txt"}){
  ifstream file(f);string s;char c;while(file>>c)if(c>='0'&&c<='6')s+=c;
  if(s.size()>600)s.resize(536);
  assert(s.size()>=536);seeds.push_back(s);
 }
 int rounds=argc>1?atoi(argv[1]):500;
 int steps=argc>2?atoi(argv[2]):3000;
 for(int r=0;r<rounds;r++){
  if(r<12||pick(4)==0){
   auto s=seeds[r%3];
   int m=s.size()+1,j=pick(m);
   if(r<6)j=(m-445);
   for(int i=0;i<M;i++)base[i]=s[i]-'0';
   for(int i=0;i<L;i++)base[M+i]=(i+j)%m?s[(i+j)%m-1]-'0':pick(6);
   start(base);
  }else {start(best);shake(1+pick(40),1+pick(20));}
  run(r,steps);
  if(r%100==99)cout<<"progress "<<r+1<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
}
