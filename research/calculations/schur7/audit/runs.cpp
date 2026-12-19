// Compile by including the solver implementation from vector.cpp.
#include <map>
#define main search_palindromic_seeds_main
#include "vector.cpp"
#undef main
constexpr int M=N;
int main(int argc,char**argv){
 int R=argc>1?atoi(argv[1]):48;
 int limit=argc>2?atoi(argv[2]):5000;
 string raw;cin>>raw;assert(raw.size()==M-1);
 ifstream cases("survivors-r"+to_string(R)+".tsv");assert(cases);
 string hdr;getline(cases,hdr);
 ofstream out("runs-r"+to_string(R)+".tsv");
 out<<"k\tp\tgreedy\tanchor_conflicts\tbound\tnodes\n";
 Solver S;S.limit=limit;
 vector<array<int,5>> active;
 int c[N+1]={};
 int k,p,lb,old=0,ncase=0,cut=0; map<string,pair<int,int>> memo;
 long long nodes=0;
 while(cases>>k>>p>>lb){
   if(k!=old){
    old=k;active.clear();
    for(int i=1;i<M;i++)c[i]=raw[i*k%M-1]-'0';
    for(int x=1;2*x<=M;x++)for(int y=x;x+y<=M;y++) if(c[x]==c[y]){
      if(x>1&&c[x+y-1]==c[x])active.push_back({y+1,x+y-1,x,y,x+y});
      if(x+y<=M-2&&c[x+y+1]==c[x])active.push_back({1,x,x+1,y+1,x+y+2});
    }
   }
   string seed;seed.reserve(N);
   int t=(p==M?c[M-1]:c[p]);
   // Anchor at the run color. Every candidate with <=R edits
   // to old positions is at Hamming distance <=R+1 from this anchor.
   for(int i=1;i<=M;i++)seed+=char('0'+(i==p?t:c[i-(i>p)]));
   if(memo.count(seed)){
     auto [b,count]=memo.at(seed);
     ++ncase;if(b<0)++cut;
     out<<k<<'\t'<<p<<'\t'<<lb<<'\t'<<count<<'\t'<<(b<0?-1:b-1)<<'\t'<<0<<'\n';
     continue;
   }
   vector<edge> bad;
   for(auto [l,r,x,y,z]:active)if(l<=p&&p<=r)bad.push_back({x,y,z});
   assert(bad.size()>=size_t(lb));
   for(int x=1;2*x<=p;x++)if(seed[x-1]==('0'+t)&&seed[p-x-1]==('0'+t))bad.push_back({x,p-x,p});
   for(int x=1;x+p<=M;x++)if(seed[x-1]==('0'+t)&&seed[x+p-1]==('0'+t))bad.push_back({min(x,p),max(x,p),x+p});
   S.init(seed,1,bad);assert(S.bad.size()==bad.size());S.k=k;S.P=p;
   int b=S.bound(S.bad,R+1,true);
   memo[seed]={b,(int)bad.size()};
   ++ncase;nodes+=S.nodes;
   if(b<0)++cut;
   else assert(b>R+1);
   out<<k<<'\t'<<p<<'\t'<<lb<<'\t'<<bad.size()<<'\t'<<(b<0?-1:b-1)<<'\t'<<S.nodes<<'\n';
   if(ncase%30==0)out.flush();
 }
 cout<<"radius="<<R<<" cases="<<ncase<<" cutoffs="<<cut<<" nodes="<<nodes<<" limit="<<limit<<" distinct="<<memo.size()<<endl;
}
