/*
  Cyclic conflict walk for palindromic Schur colorings.
  Period P means N=P-1. For 3|P keep two different colors at P/3
  and 2P/3. Each of those classes behaves symmetrically for all
  signed triples except the forbidden constant triple, which is omitted.
*/
#include<bits/stdc++.h>
using namespace std;
const int MAX=2100;
using u64=uint64_t;
struct Rng {
    u64 state;
    unsigned operator()(){state^=state<<13; state^=state>>7;state^=state<<17;return state>>32;}
    int num(int n){return (u64(operator()())*n)>>32;}
    double unit(){return (operator()()+.5)/4294967296.;}
};
struct Class {
    short sm[2*MAX+10];
    int elem[MAX],at[MAX],sz;
    void init(){memset(this,0,sizeof(*this));}
    bool has(int i) const{return at[i]!=0;}
    int pairs(int v,int P)const{return sm[v]+sm[P+v];}
    void insert(int v){elem[++sz]=v;at[v]=sz;}
    void erase(int v){int j=at[v],e=elem[sz--];elem[j]=e;at[e]=j;at[v]=0;}
    template<int sign> void update(int v,int P){
        int w=P-v;
        if(sign<0){erase(v);if(w!=v)erase(w);}
        sm[v+v]+=sign; // sm[P] unused
        if(v!=w){
            sm[w+w]+=sign;
            for(int j=1;j<=sz;j++){
                int z=elem[j];sm[v+z]+=2*sign;sm[w+z]+=2*sign;
            }
        } else {
            for(int j=1;j<=sz;j++)sm[v+elem[j]]+=2*sign;
        }
        if(sign>0){insert(v);if(w!=v)insert(w);}
    }
};
struct Walk {
    int P,m,n,f,cut=0,force=0,hard=0;
    bool fixed(int i)const{return i==161||i==cut-161||(hard&&i==P-2*cut);}
    Class B[7];
    int c[MAX],orig[MAX],best[MAX],local[MAX],tabu[MAX][7],pen[MAX][7];
    int score,bestval,localval,iter,last,run;
    Rng rng;
    string prefix;
    double started;
    void init(int period,u64 seed,string file,string outprefix){
        P=period; m=P/2;f=P%3?-1:P/3;n=m+(f>0);iter=0;bestval=INT_MAX;
        rng.state=seed+0xb689fe3353a258d5ULL;
        ifstream in(file); string text((istreambuf_iterator<char>(in)),istreambuf_iterator<char>());
        int len=0;
        for(char a:text)if(a>='0'&&a<='6')orig[++len]=a-'0';
        assert(len>=m);
        if(f>0)orig[n]=orig[f]==6?0:6;
        started=1.*clock()/CLOCKS_PER_SEC;
        prefix=outprefix;
    }
    int pos(int i)const{return i>m?f:i;}
    int gain(int i,int v)const{
        int x=pos(i);
        if(v==6 && i<cut)return 1000000;
        const auto& b=B[v];
        int s=b.pairs(x,P);
        if(x==f){if(c[i]!=v&&b.has(x))return 1000000;s-=c[i]==v;}
        else s+=(c[i]==v?-1:1)*int(b.has(2*x));
        return (2*x==P?1:2)*s;
    }
    int raw(int i)const{return B[c[i]].pairs(pos(i),P)-int(pos(i)==f);}
    int objective()const{
        int val=0;for(int i=1;i<=n;i++)val+=(2*i==P?1:2)*raw(i);
        assert(val%3==0);return val/3;
    }
    void reset(int *a){
        for(auto &b:B)b.init();
        for(int i=1;i<=n;i++){c[i]=fixed(i)?(i==P-2*cut?5:force):a[i];B[c[i]].update<1>(pos(i),P);}
        score=objective();localval=INT_MAX;last=iter;
        memset(tabu,0,sizeof(tabu));memset(pen,0,sizeof(pen));
    }
    void move(int i,int v,int hold=0){
        assert(!fixed(i));if(c[i]==v)return;
        int x=pos(i),u=c[i],delta=gain(i,v)-gain(i,u);
        assert(delta<100000);
        score+=delta;
        B[u].update<-1>(x,P); B[v].update<1>(x,P); c[i]=v;
        tabu[i][u]=iter+hold;
    }
    string name()const{return prefix+to_string(P)+".json";}
    void emit(){
        ofstream out(name());
        out<<"{\"colors\":[";
        for(int i=1;i<P;i++){int j= i>m ? (P-i==f?n:P-i):i;out<<(i==1?"":",")<<c[j];}
        out<<"]}\n";
    }
    void consider(){
        if(score<localval){localval=score;copy(c,c+n+1,local);last=iter;}
        if(score<bestval){
            int d=0;for(int i=1;i<=n;i++)d+=(c[i]!=orig[i]);
            bestval=score;copy(c,c+n+1,best);
            assert(score==objective());
            if(!score){emit();cout<<"FOUND "<<P-1<<" "<<name()<<endl;exit(0);}
        }
    }
    void kick(int k,int maxcost){
        for(int tries=0;tries<k*16&&k>0;tries++){
            int i=1+rng.num(n);if(fixed(i))continue;
            int val=INT_MAX,win=-1;
            int t=1+rng.num(24);
            for(int v=0;v<7;v++)if(c[i]!=v){
                int d=gain(i,v)-gain(i,c[i]);
                if(d>maxcost)continue;
                int w=d*5+rng.num(t);
                if(w<val){val=w;win=v;}
            }
            if(win>=0){move(i,win,1+rng.num(4));k--;}
        }
    }
    void search(int steps,int mode,int randomquant,int tabuLen,int stop){
        int bad[MAX];
        for(int j=0;j<steps;j++){
            iter++;
            if(((j&4095)==0)&&score!=objective())abort();
            int size=0;
            for(int i=1;i<=n;i++)if(raw(i)>0&&!fixed(i))bad[size++]=i;
            if(!size){consider();return;}
            int stale=iter-last;
            if(stale>=stop)return;
            if((mode&4)&&rng.num(100)<8)kick(1,rng.num(5)*2);
            int ntest;
            switch(mode&3){
                case 0:ntest=size;break;
                case 1:ntest=1;break;
                case 2:ntest=1+rng.num(min(size,5));break;
                default:ntest=1+rng.num(size);break;
            }
            int bestScore=INT_MAX,win=-1,moveTo=-1;
            int t=randomquant;
            if(stale>80)t+=min(160,stale/6);
            for(int l=0;l<ntest;l++){
                int i=(ntest==size?bad[l]:bad[rng.num(size)]);
                int old=c[i],e=gain(i,old);
                for(int v=0;v<7;v++)if(v!=old){
                    int d=gain(i,v)-e;
                    if(d>100000)continue;
                    int val=d*32;
                    if((mode&8)&&stale>10)val+=pen[i][v]-pen[i][old];
                    if(tabu[i][v]>iter&&d+score>=localval)val+=400;
                    val+=rng.num(t);
                    if(val<bestScore){bestScore=val;win=i;moveTo=v;}
                }
            }
            if(mode&8){
                if((iter&3)==0)for(int l=0;l<size;l++)pen[bad[l]][c[bad[l]]]+=4+min(stale/100,8);
                if((iter&255)==0)for(int i=1;i<=n;i++)for(auto &a:pen[i])a=a*3/4;
            }
            assert(win>0);move(win,moveTo,1+rng.num(tabuLen));
            consider();
            if((mode&16)&&stale%200==199)kick(4+rng.num(8),8);
        }
    }
    void portfolio(int rounds,int steps){
        for(run=0;run<rounds;run++){
            int mode=rng.num(32);
            reset(run&&rng.num(6)?best:orig);
            consider();
            if(run)kick(rng.num(150),2*rng.num(12));
            search(steps,mode,1+rng.num(210),1+rng.num(23),steps);
            if(run%100==99)cout<<"progress p="<<P<<" r="<<run+1<<" it="<<iter<<" t="<<(1.*clock()/CLOCKS_PER_SEC-started)<<endl;
        }
    }
};

int main(int argc,char**argv){
    int pattern[162]={};
    int j=0;char ch;
    ifstream input("../template/5-lower-160.txt");
    while(input>>ch)if(ch>='0'&&ch<='4')pattern[++j]=ch-'0';
    assert(j==160);
    for(int m:{537,541,535,539,543,533,545,531,529})for(int p:{1780,1782,1785,1783}){
        int best=99999,n=0;
        for(int u:{2})for(int v=1;v<=80;v++)if(gcd(v,161)==1){
            Walk w;
            w.init(p,p*33+m*97+v,"../base.json","wide-"+to_string(m)+"-"+to_string(u)+"-"+to_string(v)+"-");
            w.cut=m;
            for(int i=1;i<=w.m;i++){
                int r=(u*i)%m,k=min(r,m-r);
                int c=k>0&&k!=161&&(k<=(m-161)/2||k==m-322)?pattern[k*v%161]:5;
                w.orig[i]= i==m || i>=m+61 ? 6 : c;
            }
            if(w.f>0)w.orig[w.n]=w.orig[w.f]==6?0:6;
            w.force=pattern[(m-322)*v%161];
            w.hard=0;w.portfolio(2,700);
            w.hard=1;w.portfolio(1,820);
            n++;
            if(w.bestval<best||w.bestval<=6){
                best=min(best,w.bestval);
                cout<<"try m="<<m<<" p="<<p<<" u="<<u<<" v="<<v<<" best="<<w.bestval<<" t="<<1.*clock()/CLOCKS_PER_SEC<<endl;
            }
            if(w.bestval<=4){copy(w.best,w.best+w.n+1,w.c);w.emit();}
        }
        cout<<"done m="<<m<<" p="<<p<<" n="<<n<<" best="<<best<<" t="<<1.*clock()/CLOCKS_PER_SEC<<endl;
    }
}
