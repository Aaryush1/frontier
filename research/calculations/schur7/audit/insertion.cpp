// Compile by including the solver implementation from overlap.cpp.
#define main search_palindromic_seeds_main
#include "overlap.cpp"
#undef main
constexpr int M=N;
int main(int argc,char**argv){
 int R=argc>1?atoi(argv[1]):48;
 int limit=argc>2?atoi(argv[2]):5000;
 string raw;cin>>raw;assert(raw.size()==M-1);
 ifstream cases("survivors-r"+to_string(R)+".tsv");assert(cases);
 string hdr;getline(cases,hdr);
 ofstream out("insert-r"+to_string(R)+".tsv");
 out<<"k\tp\tgreedy\tanchor_conflicts\tbound\tnodes\n";
 Solver S;S.limit=limit;
 vector<array<int,5>> active;
 int c[N+1]={};
 int k,p,lb,old=0,ncase=0,cut=0;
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
   // Set arbitrary anchor color 0 at p. Every candidate with <=R edits
   // to old positions is at Hamming distance <=R+1 from this anchor.
   for(int i=1;i<=M;i++)seed+=char('0'+(i==p?0:c[i-(i>p)]));
   vector<edge> bad;
   for(auto [l,r,x,y,z]:active)if(l<=p&&p<=r)bad.push_back({x,y,z});
   assert(bad.size()>=size_t(lb));
   for(int x=1;2*x<=p;x++)if(seed[x-1]=='0'&&seed[p-x-1]=='0')bad.push_back({x,p-x,p});
   for(int x=1;x+p<=M;x++)if(seed[x-1]=='0'&&seed[x+p-1]=='0')bad.push_back({min(x,p),max(x,p),x+p});
   S.init(seed,1,bad);assert(S.bad.size()==bad.size());S.k=k;S.P=p;
   int b=S.bound(S.bad,R+1,true);
   ++ncase;nodes+=S.nodes;
   if(b<0)++cut;
   else assert(b>R+1);
   out<<k<<'\t'<<p<<'\t'<<lb<<'\t'<<bad.size()<<'\t'<<(b<0?-1:b-1)<<'\t'<<S.nodes<<'\n';
   if(ncase%1000==0)out.flush();
 }
 cout<<"radius="<<R<<" cases="<<ncase<<" cutoffs="<<cut<<" nodes="<<nodes<<" limit="<<limit<<endl;
}
