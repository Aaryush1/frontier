#define main single_search
#include "replace.cpp"
#undef main
using perm15=array<int,15>;
vector<perm15> sym;
int lookup[10][10];
void autoRec(vector<int> f={}) {
    int n=f.size();
    if(n==10){
        perm15 pi;
        for(int i=0;i<10;i++)for(int j=0;j<i;j++){
            if(lookup[i][j]>=0)pi[lookup[i][j]]=lookup[f[i]][f[j]];
        }
        sym.push_back(pi);return;
    }
    for(int i=0;i<10;i++){
        bool ok=1;
        for(int j=0;j<n;j++)if(f[j]==i||((lookup[j][n]>=0)!=(lookup[f[j]][i]>=0)))ok=0;
        if(ok){f.push_back(i);autoRec(f);f.pop_back();}
    }
}
pins decode(int k){
   pins p;
   for(int i=4;i>=0;i--)p[i]=k%15,k/=15;
   return p;
}
pins relabel(pins p,perm15 f){for(int&x:p)x=f[x];return p;}
int orbit[cap],dense[cap];
vector<int> repr,drepr;
void buildsym(){
    memset(lookup,-1,sizeof(lookup));
    for(int v=0;v<10;v++)for(int w=0;w<v;w++)
        for(int x:stars[6*v])for(int y:stars[6*w])if(x==y)lookup[v][w]=lookup[w][v]=x;
    autoRec();
    cerr<<"aut "<<sym.size()<<"\n";assert(sym.size()==120);
    fill_n(orbit,cap,-1);fill_n(dense,cap,-1);
    for(int h=0;h<cap;h++){
        if(orbit[h]!=-1)continue;
        pins q=decode(h);
        for(auto pi:sym)orbit[enc(relabel(q,pi))]=repr.size();
        repr.push_back(h);
    }
    cerr<<"orbits "<<repr.size()<<"\n";
}
int denseId(int o){
    if(dense[o]<0){
        dense[o]=drepr.size();
        drepr.push_back(o);
    }
    return dense[o];
}
map<vector<int>,string> uniqueSig;
void readAll(){
    string s;Pole p;long long graphs=0,empty=0;
    vector<bool> seen(repr.size());
    while(cin>>s){
        p.readGraph(s);
        vector<int> present;
        auto done=[&](int*v){
            int e=p.e;
            int a=orbit[enc({v[e-5],v[e-4],v[e-3],v[e-2],v[e-1]})];
            if(!seen[a]){seen[a]=1;present.push_back(a);}
            return false;
        };
        fill_n(p.v,64,-1);
        for(int j=0;j<3;j++)p.v[p.seq[0][j]]=stars[0][j];
        p.visit(1,done);
        if(present.empty())empty++;
        for(int o:present)seen[o]=0;
        sort(present.begin(),present.end());
        if(!present.empty())uniqueSig.try_emplace(present,s);
        if(++graphs%10000==0)cerr<<"g "<<graphs<<" unique "<<uniqueSig.size()<<"\n";
    }
    cerr<<"graphs "<<graphs<<" empty "<<empty<<" unique "<<uniqueSig.size()
        <<" nodes "<<p.steps<<" assignments "<<p.count<<"\n";
    ofstream f("raw.txt");
    for(auto&[a,s]:uniqueSig){ f<<s;for(int v:a)f<<" "<<v; f<<"\n";}
}
void loadAll(){
    ifstream f("raw.txt");string l;
    assert(f.good());
    while(getline(f,l)){
        stringstream ss(l);string g; ss>>g;
        vector<int> a;int v;
        while(ss>>v)a.push_back(v);
        uniqueSig.emplace(a,g);
    }
}
#ifndef TABLE_ONLY
int main(int argc,char**argv){
    init();context();buildsym();
    if(argc==1)readAll();else loadAll();
    set<int> fs;
    for(auto p:Frows)fs.insert(orbit[enc(p)]);
    uniqueSig.try_emplace(vector<int>(fs.begin(),fs.end()),"P:F");
    map<vector<int>,pair<string,int>> full;
    for(auto&[sig,g]:uniqueSig)for(int j=0;j<120;j++){
        vector<int> sc;
        for(int o:sig){
            auto p=decode(repr[o]);
            sc.push_back(denseId(orbit[enc(permutePins(p,perms[j]))]));
        }
        sort(sc.begin(),sc.end());
        auto [it,fresh]=full.try_emplace(sc,make_pair(g,j));
        if(!fresh && g<it->second.first)it->second={g,j};
    }
    cerr<<"F orbits "<<fs.size()<<" dense "<<drepr.size()<<" oriented "<<full.size()<<"\n";
    ofstream gfile("classes.txt");
    for(int o:drepr)gfile<<repr[o]<<"\n";
    vector<tuple<int,vector<int>,string,int>> cand;
    for(auto&[sig,x]:full)cand.emplace_back((x.first[0]-63)*10000+sig.size(),sig,x.first,x.second);
    sort(cand.begin(),cand.end());
    vector<vector<int>> minimal;
    ofstream fout("minimal.txt");
    map<int,long long> stats;
    for(auto&[_,sig,g,j]:cand){
        bool keep=1;
        for(auto&sub:minimal)if(includes(sig.begin(),sig.end(),sub.begin(),sub.end())){keep=0;break;}
        if(keep){
            minimal.push_back(sig);stats[g[0]-63]++;
            fout<<g<<" "<<j;for(int k:sig)fout<<" "<<k;fout<<"\n";
        }
    }
    for(auto [k,v]:stats)cerr<<k<<"-vertex minima: "<<v<<"\n";
    cerr<<"minimal "<<minimal.size()<<"\n";
}
#endif
