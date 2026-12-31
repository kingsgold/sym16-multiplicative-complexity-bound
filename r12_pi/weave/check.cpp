// Six-face test for an affine nine-cell. Slopes are ambient 9-bit forms.
// No assumptions on either of the two 8D sides beyond their checked 7D cuts.
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
static int pc(int x){return __builtin_popcount(x);}
static int dot(int a,int b){return __builtin_parity(a&b);}
static void check(bool test,const char*why){if(!test)throw runtime_error(why);}
static int get(istream &f){int a;check(bool(f>>a),"truncated");return a;}
static V expand(const V&a){
    V out(1<<a.size());for(int i=1;i<int(out.size());i++)out[i]=out[i&(i-1)]^a[__builtin_ctz(i)];return out;
}
#include "interpolate.hpp"
using Forms=bitset<512>;
struct Parent{
    int id,s;V y;Forms missed;vector<pair<int,V>> maps;
    array<Forms,1024> mark;
    int seen=0;
    void read(istream &src){
        id=get(src);s=get(src);check((id==26272||id==79007)&&1<=s&&s<=3,"cell");
        int w=get(src);check(0<w&&w<4096,"offset");
        V g(9);for(int &v:g){v=get(src);check(v>0&&v<65536,"basis");}
        y=expand(g);check(count(y.begin(),y.end(),0)==1&&y[256]==65535,"rank");
        for(int &v:y)v^=(w&1023)+3072*((w>>10)&1)+61440*((w>>11)&1);
        check(supports(y,9).empty(),"support");
        int n=get(src);check(0<=n&&n<=128,"group");
        for(int k=0;k<n;k++){
            int z=get(src);check(z>=0&&z<512,"sign");
            V a(9);for(int &v:a){v=get(src);check(v>0&&v<512,"generator");}
            V m=expand(a);Forms used;
            for(int j=0;j<512;j++){
                int x=z;for(int t=0;t<9;t++)x^=dot(j,a[t])<<t;
                check(!used[x]&&pc(y[x])==pc(y[j]),"action");used.set(x);
            }
            maps.emplace_back(z,move(m));
        }
        int gaps=get(src);check(gaps>=3&&gaps<=511,"holes");
        for(int j=0;j<gaps;j++){int v=get(src);check(v>0&&v<512&&!missed[v],"slope");missed.set(v);}
        for(auto &[z,m]:maps)for(int j=0;j<512;j++)check(missed[j]==missed[m[j]],"missing action");
        int m=get(src);check(m>0&&m<=512,"sides");
        while(m--){
            int idx=get(src),p=get(src),b=get(src),off=get(src);
            check(idx>0&&p>0&&p<512&&missed[p]&&(b==0||b==1),"face");
            V a(8);for(int&v:a){v=get(src);check(v>0&&v<65536,"face basis");}
            V x=expand(a);int j=0;
            for(int k=0;k<512;k++)if(dot(k,p)==b){check((x[j]^off)==y[k],"section");j++;}
            check(get(src)==idx,"flag row");
            int pivot=p&-p;
            for(int t=1;t<256;t++){
                int flag=get(src);check(0<=flag&&flag<=2,"side bit");if(!flag)continue;
                int u=(t&(pivot-1))|((t&-pivot)<<1);
                mark[p+512*b].set(u).set(u^p);
            }
        }
        // Independent closure on labelled (slope,side,second slope) triples.
        vector<pair<int,int>> queue;
        for(int z=1;z<1024;z++)for(int t=1;t<512;t++)if(mark[z][t])queue.emplace_back(z,t);
        for(size_t j=0;j<queue.size();j++){
            auto [key,t]=queue[j];int p=key&511;
            for(auto &[off,a]:maps){
                int k=a[p]+512*((key>>9)^dot(off,p)),v=a[t];
                if(!mark[k][v]){mark[k].set(v);queue.emplace_back(k,v);}
            }
        }
        seen=int(queue.size());
    }
    void walk(int p,int q,ostream&out,int &live,int &nlinear,int &nmixed)const{
        // h=pq. A member in L whose 8D face is strong ends this branch
        // after gifting h. Otherwise try every certified two-equation face.
        array<bool,1024> fallback{};
        for(int t=1;t<1024;t++)fallback[t]=(t<512&&!missed[t]);
        for(int e:{p,q,p^q})for(int b=0;b<=1;b++){
            const Forms &ok=mark[e+512*b];if(ok.none())continue;
            int add=e==p?(b?q:0):e==q?(b?p:0):(b?0:p);
            for(int j=1;j<1024;j++){
                int v=(j&511)^((j&512)?add:0);
                if(!v||v==e||ok[v])fallback[j]=true;
            }
        }
        int clear=0;bool some=false;
        for(int a=1;a<1024;a++)for(int b=a+1;b<1024;b++)if(b<(a^b)){
            if(fallback[a]||fallback[b]||fallback[a^b]){clear++;continue;}
            if(b<512)nlinear++;else nmixed++;
            some=true;out<<id<<' '<<s<<' '<<p<<' '<<q<<' '<<a<<' '<<b<<'\n';
        }
        live+=some;check(clear<=174251,"tally");
    }
    void verify(ostream &ledger,ostream &out)const{
        int first=0,open=0,linear=0,mixed=0;
        for(int i=1;i<512;i++)if(missed[i])for(int j=i+1;j<512;j++)if(j<(i^j)&&missed[j]&&missed[i^j]){
            first++;walk(i,j,out,open,linear,mixed);
        }
        ledger<<id<<' '<<s<<' '<<seen<<' '<<first<<' '<<open<<' '<<linear<<' '<<mixed<<'\n';
    }
};
int main(int argc,char**argv){try{
    check(argc==4,"args");ifstream src(argv[1]);ofstream ledger(argv[2]),out(argv[3]);check(src&&ledger&&out,"paths");
    check(get(src)==6,"count");set<pair<int,int>> cells;
    for(int j=0;j<6;j++){Parent t;t.read(src);check(cells.insert({t.id,t.s}).second,"repeated");t.verify(ledger,out);}
    string tail;check(!(src>>tail),"trailing");ledger.close();out.close();check(ledger.good()&&out.good(),"output");
    cout<<"CROSSED 6"<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
