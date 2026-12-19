/*
  Cyclic transfer and exhaustive one-gap insertions. Input one line of base-7
  digits, no delimiters. C++17. Scores count all unordered Schur triples.
*/
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Scores=array<int,7>;
using Key=tuple<int,int,int,int>;
int main(int argc,char**argv){
    string raw;
    if(!(cin>>raw))return 1;
    int m=raw.size()+1;
    vector<int> orig(m,-1),c(m),events(m+2);
    for(int i=1;i<m;i++) {
        orig[i]=raw[i-1]-'0';
        assert(orig[i]>=0&&orig[i]<7);
    }
    long long cyclic_pairs=0,cyclic_conflicts=0;
    for(int y=1;y<m;y++) for(int x=1;x<=y;x++) {
        cyclic_pairs++;
        cyclic_conflicts+=orig[x]==orig[y] && orig[x]==orig[(x+y)%m];
    }
    cout<<"modulus "<<m<<" cyclic unordered pairs "<<cyclic_pairs<<" cyclic conflicts "<<cyclic_conflicts<<endl;
    if(cyclic_conflicts)return 2;
    long long slots=0,trials=0;
    int units=0;
    map<int,Key> best;
    map<int,int> histogram;
    Key overall={INT_MAX,-1,-1,-1};
    ofstream table("gap-best.tsv");
    table<<"multiplier\tgap\tcolor\tbad\told_only\n";
    for(int k=1;k<m;k++) {
        if(gcd(k,m)!=1)continue;
        units++;
        for(int i=1;i<m;i++) c[i]=orig[(i*k)%m];
        fill(events.begin(),events.end(),0);
        // x,y denote ORIGINAL summands, 1<=x<=y. If neither
        // summand nor the sum hits the inserted position, the only
        // changes occur when both summands lie on one side of it
        // and at least one of the three positions has shifted.
        for(int x=1; x<=m/2; x++) for(int y=x; x+y<=m; y++) {
            if(c[x]!=c[y])continue;
            if(c[x+y-1]==c[x]) {
                events[y+1]++;
                events[x+y]--;
            }
            if(x+y<=m-2&&c[x+y+1]==c[x]) {
                events[1]++;
                events[x+1]--;
            }
        }
        int left=0;
        for(int p=1;p<=m;p++){
            left+=events[p];
            assert(left>=0);
            Scores extra{};
            // sum equal to p
            for(int i=1;i<=p/2;i++)
                if(c[i]==c[p-i])extra[c[i]]++;
            // one summand equal to p, the other i
            for(int i=1;i+p<=m;i++)
                if(i==p||c[i-(i>p)]==c[i+p-1])extra[c[i+p-1]]++;
            int t=min_element(extra.begin(),extra.end())-extra.begin();
            int e=left+extra[t];
            Key rec={e,k,p,t};
            if(e<get<0>(overall)||e<=123)table<<k<<'\t'<<p<<'\t'<<t<<'\t'<<e<<'\t'<<left<<'\n';
            overall=min(overall,rec);
            for(int d:{0,1,2,4,8,16,32,64,128,256,512,888}) {
                if(min(p-1,m-p)>=d&&(!best.count(d)||rec<best[d]))best[d]=rec;
            }
            histogram[e]++;
            slots++;
            trials+=7;
        }
    }
    cout<<"units "<<units<<" gap positions "<<slots<<" trials "<<trials<<"\n";
    cout<<"min-distance best-bad k p t\n";
    for(auto [d,v]:best){
        auto [e,k,p,t]=v;
        string s;
        for(int i=1;i<=m;i++)s+=char('0'+(i==p?t:orig[((i-(i>p))*k)%m]));
        int count=0;
        for(int x=1;x<=m/2;x++)for(int y=x;x+y<=m;y++)
            count+=s[x-1]==s[y-1]&&s[x-1]==s[x+y-1];
        assert(count==e);
        cout<<d<<" "<<e<<" "<<k<<" "<<p<<" "<<t<<"\n";
        if(!e) {
            ofstream w("gap-witness.json");w<<"{\"colors\":[";
            for(int i=0;i<m;i++)w<<(i?",":"")<<s[i];
            w<<"]}\n";
        }
    }
    int j=0;
    cout<<"best histogram: ";
    for(auto [a,b]:histogram)if(++j<=10)cout<<a<<"x"<<b<<" ";
    cout<<"\n";
}
