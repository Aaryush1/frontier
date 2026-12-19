// Read connected triangle-free cubic five-poles, retain a table of all distinct
// boundary relations in the order of increasing graph size.
#define TABLE_ONLY
#include "classify.cpp"
using Word=__uint128_t;
struct Hash128 {
 size_t operator()(Word x)const{return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ULL);}
};
Word bit(int k){assert(k>=0&&k<128);return Word(1)<<k;}
int sz(Word x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
unordered_map<Word,string,Hash128> uniqueGraphs;
void process(){
    string s;
    Pole p;
    long long graphs=0,empty=0;
    ofstream dead("unrealized.txt");
    while(cin>>s){
        p.readGraph(s);
        Word m=0;
        auto done=[&](int*v){
            int e=p.e;
            auto a=orbit[enc({v[e-5],v[e-4],v[e-3],v[e-2],v[e-1]})];
            m|=bit(denseId(a));
            return false;
        };
        fill_n(p.v,64,-1);
        for(int j=0;j<3;j++)p.v[p.seq[0][j]]=stars[0][j];
        p.visit(1,done);
        if(m==0){empty++;dead<<s<<"\n";}
        else uniqueGraphs.try_emplace(m,s);
        if(++graphs%50000==0)cerr<<"g "<<graphs<<" distinct "<<uniqueGraphs.size()<<"\n";
    }
    cerr<<"graphs "<<graphs<<" empty "<<empty<<" distinct "<<uniqueGraphs.size()
        <<" nodes "<<p.steps<<" assignments "<<p.count<<"\n";
    ofstream f("allraw.txt");
    for(auto&[a,s]:uniqueGraphs)f<<s<<" "<<uint64_t(a>>64)<<" "<<uint64_t(a)<<"\n";
    cerr<<"orbits before closing "<<drepr.size()<<"\n";
}
void closeSym(){
    for(int j=0;j<120;j++)for(int i=0;i<(int)drepr.size();i++)
      denseId(orbit[enc(permutePins(decode(repr[drepr[i]]),perms[j]))]);
    cerr<<"orbits "<<drepr.size()<<"\n";
    ofstream f("alldense.txt");for(auto o:drepr)f<<repr[o]<<"\n";
}
void reload(){
    ifstream f("alldense.txt");int x;
    while(f>>x)denseId(orbit[x]);
    ifstream g("allraw.txt");string r; uint64_t a,b;
    while(g>>r>>a>>b)uniqueGraphs.try_emplace((Word(a)<<64)|b,r);
    assert(!uniqueGraphs.empty());
}
Word movePos[128][120];
void selectMin(){
    int d=drepr.size();assert(d<=128);
    for(int i=0;i<d;i++)for(int j=0;j<120;j++){
        auto p=permutePins(decode(repr[drepr[i]]),perms[j]);
        movePos[i][j]=bit(dense[orbit[enc(p)]]);
    }
    vector<tuple<int,Word,string>> profiles;
    for(auto&[v,s]:uniqueGraphs)profiles.emplace_back(s[0]*256+sz(v),v,s);
    sort(profiles.begin(),profiles.end());
    vector<Word> masks;
    ofstream out("allmin.txt");
    int n=-1,orig=0,checked=0;
    for(auto&[tag,v,s]:profiles){
        if(n!=s[0]-63){
            if(n>=0)cerr<<"through n="<<n<<" forms "<<orig<<" masks "<<masks.size()<<"\n";
            n=s[0]-63;
        }
        bool ok=true;
        for(auto m:masks)if(!(m&~v)){ok=false;break;}
        checked++;
        if(!ok)continue;
        orig++;
        Word target[120]={};
        for(int i=0;i<d;i++)if(v&bit(i))for(int j=0;j<120;j++)target[j]|=movePos[i][j];
        for(int j=0;j<120;j++){
            Word z=target[j];
            if(find(target,target+j,z)!=target+j)continue;
            masks.push_back(z);out<<s<<" "<<j;
            for(int i=0;i<d;i++)if(z&bit(i))out<<" "<<i;
            out<<"\n";
        }
    }
    cerr<<"through n="<<n<<" forms "<<orig<<" masks "<<masks.size()<<" inspected "<<checked<<"\n";
}
int main(int argc,char**argv){
    init();buildsym();
    if(argc==1){process();closeSym();}else reload();
    selectMin();
}
