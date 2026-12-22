// Exhaustive finite tests for links with a two-point vertex cover.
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
struct Trial {
    int u,v,a,b;
};
struct Stats {
    long long graphs=0, families=0, instances=0, traces=0, shared=0, adjacent=0;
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
        for (int u=1;u<m;u<<=1) for (int v=u*2;v<m;v<<=1) {
            if (!covers(u|v)) continue;
            int a=0,b=0;
            for(int e:E) {
                if (e&u) a|=e;
                if (e&v) b|=e;
            }
            trials.push_back({u,v,a&~(u|v),b&~(u|v)});
        }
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
        auto select=[&](int u,int A) {
            int best=65;
            pair<int,int> pick{};
            for (int i=1;i<m;i<<=1) if(A&i)
            for (int j=i;j<m;j<<=1) if(A&j) {
                int loss=0;
                for(Mask R=C;R;R&=R-1) loss+=!(countr_zero(R)&(u|i|j));
                if(loss<best) { best=loss; pick={i,j}; }
            }
            Mask all=0;
            int trace=-1;
            for(Mask R=C;R;R&=R-1) {
                int r=countr_zero(R);
                if(r&(u|pick.first|pick.second))continue;
                assert(trace==-1 || trace==(r&A));
                trace=r&A;
                assert(!(all&bit(r|A)));
                all|=bit(r|A);
            }
            return pick;
        };
        for(auto [u,v,A,D]:trials) {
            if(!A || !D)continue;  // The one-star proof is used for degenerate covers.
            ++counts.instances;
            counts.shared+=bool(A&D);
            counts.adjacent+=find(E.begin(),E.end(),u|v)!=E.end();
            auto [i,j]=select(u,A);
            auto [k,l]=select(v,D);
            int score=0;
            Mask traces=0,seen[2]{},together=0;
            for(Mask R=C;R;R&=R-1) {
                int r=countr_zero(R);
                score+=2*pc(r&(u|v))+bool(r&i)+bool(r&j)+bool(r&k)+bool(r&l)-4;
                traces|=bit(r&~(u|v));
            }
            assert(score>=0);
            for(Mask R=traces;R;R&=R-1) {
                ++counts.traces;
                int r=countr_zero(R);
                bool o=C&bit(r),p=C&bit(r|u|v);
                bool left=C&bit(r|u),right=C&bit(r|v);
                bool a=(r&A)!=A,b=(r&D)!=D;
                if(a&&b)assert(p);
                if(a&&!b)assert((!o||left)&&(!right||p));
                if(!a&&b)assert((!o||right)&&(!left||p));
                bool first=(o||right)&&!(r&(i|j));
                bool second=(o||left)&&!(r&(k|l));
                if(first) {
                    assert((C&bit(r|A))||(C&bit(r|A|v)));
                    assert(!(seen[0]&bit(r|A)));
                    seen[0]|=bit(r|A);
                }
                if(second) {
                    assert((C&bit(r|D))||(C&bit(r|D|u)));
                    assert(!(seen[1]&bit(r|D)));
                    seen[1]|=bit(r|D);
                }
                if(first&&second) {
                    assert(traces&bit(r|A|D));
                    assert(!(together&bit(r|A|D)));
                    together|=bit(r|A|D);
                }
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
    cout<<"n graphs families nondegenerate cells shared adjacent\n";
    for(int n=2;n<=6;++n) {
        Stats c;
        vector<int> P;
        for(int i=0;i<(1<<n);++i)if(pc(i)==2)P.push_back(i);
        for(int G=0;G<(1<<P.size());++G) {
            Graph t(n);
            for(int j=0;j<int(P.size());++j)if(G>>j&1)t.E.push_back(P[j]);
            if(t.init())t.run(c);
        }
        cout<<n<<' '<<c.graphs<<' '<<c.families<<' '<<c.instances<<' '<<c.traces
            <<' '<<c.shared<<' '<<c.adjacent<<'\n';
    }
}
