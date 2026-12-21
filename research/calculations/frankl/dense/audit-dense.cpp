// Exhaustive finite tests for clique covers and the full-support criterion.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
constexpr Mask bit(int i) { return Mask(1)<<i; }
static int pc(int i) { return popcount(unsigned(i)); }
static int choose(int n,int k) {
    int u=1;
    for(int i=1;i<=k;++i) u=u*(n+1-i)/i;
    return u;
}
struct Trial {
    int T, a, d;
};
struct Stats {
    long long graphs=0, families=0, instances=0, classes=0, low=0, rows=0;
};
struct Graph {
    int n,m,top;
    vector<int> E;
    Mask B=0, spread[64]{};
    vector<Trial> trials;
    vector<array<Mask,4>> conflicts;
    explicit Graph(int N):n(N),m(1<<n),top(m-1) {}
    bool covers(int s) const {
        for(int e:E) if(!(s&e))return false;
        return true;
    }
    bool clique(int s) const {
        for(int i=1;i<m;i<<=1) if(s&i)
        for(int j=i*2;j<m;j<<=1) if(s&j)
            if(find(E.begin(),E.end(),i|j)==E.end())return false;
        return true;
    }
    bool canonical() const {
        vector<int> p(n);
        iota(p.begin(),p.end(),0);
        do {
            vector<int> c;
            for(int e:E) {
                int w=0;
                for(int i=0;i<n;++i) if(e>>i&1) w|=1<<p[i];
                c.push_back(w);
            }
            sort(c.begin(),c.end());
            if(c<E)return false;
        } while(next_permutation(p.begin(),p.end()));
        return true;
    }
    bool init() {
        int s=0;
        for(int e:E)s|=e;
        if(s!=top)return false;
        int a=0;
        for(int t=1;t<m;++t)if(covers(t)) {
            a=max(a,n-pc(t));
            if(pc(t)>=3 && clique(t))trials.push_back({t,1,1});
        }
        if(n>=2*a && (n/a)*(n-2*a)>=choose(a+3,4))
            trials.push_back({top,a,n/a});
        if(trials.empty() || !canonical())return false;
        // All minimal vertex covers, and the unions they generate.
        for(int t=1;t<m;++t)if(covers(t)) {
            bool minimal=true;
            for(int i=1;i<m;i<<=1)if((t&i) && covers(t^i))minimal=false;
            if(!minimal)continue;
            Mask W=bit(t);
            for(Mask Z=B;Z;Z&=Z-1)W|=bit(countr_zero(Z)|t);
            B|=W;
        }
        for(int u=0;u<m;++u) {
            spread[u]=bit(u);
            bool hits=true;
            for(Mask Z=B;Z;Z&=Z-1) {
                int v=countr_zero(Z);
                spread[u]|=bit(v|u);
                if(!(v&u))hits=false;
            }
            if(pc(u)<=2)assert(hits==(find(E.begin(),E.end(),u)!=E.end()));
        }
        for(int T=0;T<2*m;++T)if(pc(T)==4) {
            array<Mask,4> c{};int k=0;
            for(int i=1;i<=m;i<<=1)if(T&i) {
                for(int u=0;u<m;++u) {
                    if((B&bit(u)) && (u&T)==i)c[k]=~Mask(0);
                    if(((m|u)&T)==i)c[k]|=bit(u);
                }
                ++k;
            }
            conflicts.push_back(c);
        }
        return true;
    }
    bool rank(Mask C) const {
        for(auto q:conflicts)if((q[0]&C)&&(q[1]&C)&&(q[2]&C)&&(q[3]&C))return false;
        return true;
    }
    void test(Stats &counts,Mask C) const {
        ++counts.families;
        int b=popcount(B), c=popcount(C), freq=c;
        for(int j=1;j<m;j<<=1) {
            int f=0;
            for(Mask Z:array<Mask,2>{B,C})
                for(Mask R=Z;R;R&=R-1)f+=bool(countr_zero(R)&j);
            freq=max(freq,f);
        }
        assert(2*freq>=1+b+c);
        for(auto [T,a,d]:trials) {
            ++counts.instances;
            int spent=0;
            Mask Y[64]{};
            for(Mask R=C;R;R&=R-1) {
                int u=countr_zero(R);
                Y[u&~T]|=bit(u);
                spent+=pc(u&T);
            }
            assert(spent>=c*a);
            for(Mask R:Y)if(R) {
                ++counts.classes;
                int high=0,cost=0,surplus=0;
                for(;R;R&=R-1) {
                    ++counts.rows;
                    int u=countr_zero(R),v=pc(u&T);
                    cost+=max(0,a-v);
                    surplus+=max(0,v-a);
                    high+=v>=pc(T)-a;
                }
                if(cost) { ++counts.low; assert(high>=d); }
                assert(cost<=choose(a+3,4) && surplus>=cost);
            }
        }
    }
    void run(Stats &counts) const {
        ++counts.graphs;
        set<Mask> seen;
        for(int u=0;u<m;++u)for(int v=u;v<m;++v) {
            Mask C=spread[u]|spread[v]|spread[u|v];
            if(seen.insert(C).second && rank(C))test(counts,C);
        }
    }
};
int main() {
    cout<<"n graphs families instances classes positiveDeficit rows\n";
    for(int n=3;n<=6;++n) {
        Stats c;
        vector<int> P;
        for(int i=0;i<(1<<n);++i)if(pc(i)==2)P.push_back(i);
        for(int G=0;G<(1<<P.size());++G) {
            Graph t(n);
            for(int j=0;j<int(P.size());++j)if(G>>j&1)t.E.push_back(P[j]);
            if(t.init())t.run(c);
        }
        cout<<n<<' '<<c.graphs<<' '<<c.families<<' '<<c.instances<<' '<<c.classes
            <<' '<<c.low<<' '<<c.rows<<'\n';
    }
}
