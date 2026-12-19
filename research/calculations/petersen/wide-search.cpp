// Structured search for a counterexample using three interchangeable poles.
#define TABLE_ONLY
#include "classify.cpp"

using U=__uint128_t;
int pc(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
U bit(int k){return U(1)<<k;}
struct Record{U m;int n;string g;int orient; vector<int> a;};
vector<Record> entries;
int col[3][225][225];
int d=0;
U compat[128][128];
int swapper[8][128];
int startN[20];
int weight[128];
U swapmask(Record&r,int k){U z=0;for(int i:r.a)z|=bit(swapper[k][i]);return z;}
void build(){
  init();buildsym();ifstream f("alldense.txt");int k;
  fill_n(dense,cap,-1);
  while(f>>k)denseId(orbit[k]);
  d=drepr.size();assert(d==106);
  memset(col,-1,sizeof(col));
  for(int i=0;i<d;i++){
    pins p=decode(repr[drepr[i]]);
    for(int q=0;q<8;q++){
      auto a=p;if(q&1)swap(a[0],a[1]);if(q&2)swap(a[2],a[3]);
      if(q&4){swap(a[0],a[2]);swap(a[1],a[3]);}
      swapper[q][i]=dense[orbit[enc(a)]];
      assert(swapper[q][i]>=0);
    }
    for(auto pi:sym){
      auto a=relabel(p,pi);
      for(int j=0;j<3;j++)if(a[4]==stars[0][j])
        col[j][15*a[0]+a[1]][15*a[2]+a[3]]=i;
    }
  }
  int tri=0;
  for(int l=0;l<225;l++)for(int m=0;m<225;m++)if(col[0][l][m]>=0)
  for(int r=0;r<225;r++)if(col[1][m][r]>=0&&col[2][r][l]>=0){
      int i=col[0][l][m],j=col[1][m][r],k=col[2][r][l];
      if(!(compat[i][j]&bit(k)))tri++;
      compat[i][j]|=bit(k);
  }
  ifstream g("allmin.txt");string s;
  while(getline(g,s)){
    stringstream ss(s);Record t={};ss>>t.g>>t.orient;
    t.n=t.g[0]-63;
    while(ss>>k){t.a.push_back(k);t.m|=bit(k);weight[k]++;}
    entries.push_back(t);
  }
  for(int k=0;k<20;k++){
    startN[k]=0;
    for(auto&r:entries)if(r.n<k)startN[k]++;
  }
  assert(entries.size()==52859);
  cerr<<"triples of orbit types "<<tri<<" minima "<<entries.size()<<"\n";
}
struct Hash128 {
  size_t operator()(U x) const{return std::hash<uint64_t>()(uint64_t(x))^(uint64_t(x>>64)*0x9e3779b97f4a7c15ULL);}
};
alignas(64) uint64_t missingRows[14][256][832];
void buildTables(){
    for(int blk=0;blk<14;blk++){
      for(int col=0;col<8;col++)for(int id=0;id<(int)entries.size();id++){
        if(!(entries[id].m&bit(8*blk+col)))missingRows[blk][1<<col][id/64]|=uint64_t(1)<<(id%64);
        missingRows[blk][0][id/64]|=uint64_t(1)<<(id%64);
      }
      for(int i=1;i<256;i++)if(i&(i-1)){
        for(int w=0;w<832;w++)missingRows[blk][i][w]=missingRows[blk][i&-i][w]&missingRows[blk][i&(i-1)][w];
      }
    }
}
int main(int argc,char**argv){
  build();buildTables();
  U all=bit(d)-1;
  vector<int> A,B;
  for(int a=0;a<int(entries.size());a++){
    auto&r=entries[a];bool pass=1;
    for(int x=1;x<8;x++)if(swapmask(r,x)<r.m)pass=0;
    if(pass)A.push_back(a);
    if(swapmask(r,2)>=r.m)B.push_back(a);
  }
  cerr<<"first: "<<A.size()<<" second: "<<B.size()<<"\n";
  long long countPairs=0,gh=0,neg=0;
  int freq[130]={};
  for(int a:A){
    auto&r=entries[a];
    U forbid[128]={};
    for(int i:r.a)for(int j=0;j<d;j++)forbid[j]|=compat[i][j];
    for(int b:B){
      auto&t=entries[b];
      if(t.n<r.n)continue;
      U fm=0;
      for(int j:t.a)fm|=forbid[j];
      int size=pc(all^fm);freq[size]++;countPairs++;
      if(size<10)continue;
      int lo=startN[r.n];
      int hi=(51-r.n-t.n>=17?(int)entries.size():startN[52-r.n-t.n]);
      const uint64_t *row[14];
      for(int j=0;j<14;j++)row[j]=missingRows[j][(fm>>(j*8))&255];
      int begin=lo/64,end=(hi+63)/64;
      gh+=hi-lo;
      for(int uidx=begin;uidx<end;uidx++){
        uint64_t ok=row[0][uidx]&row[1][uidx]&row[2][uidx]&row[3][uidx]&row[4][uidx]&row[5][uidx]&row[6][uidx]&row[7][uidx]&row[8][uidx]&row[9][uidx]&row[10][uidx]&row[11][uidx]&row[12][uidx]&row[13][uidx];
        while(ok){
          int c=uidx*64+__builtin_ctzll(ok);
          ok&=ok-1;
          if(c<lo||c>=hi)continue;
          auto&u=entries[c];
          assert(!(fm&u.m));
          neg++;
          cout<<a<<" "<<b<<" "<<c<<" "<<r.n+t.n+u.n+1<<" "<<r.g<<":"<<r.orient<<" "<<t.g<<":"<<t.orient<<" "<<u.g<<":"<<u.orient<<"\n";
          if(neg>=10000)return 1;
        }
      }
    }
    if(argc>1&&a>=atoi(argv[1]))break;
    if(a%200==0)cerr<<"at "<<a<<" pairs "<<countPairs<<" comparisons "<<gh<<" missed "<<neg<<"\n";
  }
  cerr<<"pairs "<<countPairs<<" comparisons "<<gh<<" missed "<<neg<<"\n";
  for(int i=0;i<=d;i++)if(freq[i])cerr<<i<<":"<<freq[i]<<" ";cerr<<"\n";
}
