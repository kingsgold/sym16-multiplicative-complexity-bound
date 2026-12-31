// Every unresolved ten-cell lives over an exceptional labelled triple.
// Remove a flag only when the exact opposite sheet has full demand four.
#include <bits/stdc++.h>
using namespace std;using V=vector<int>;
static void need(bool t,const char*s){if(!t)throw runtime_error(s);}
static int get(istream&f){int x;need(bool(f>>x),"truncated");return x;}
static int enc(int t){return (t&1023)+3072*((t>>10)&1)+61440*((t>>11)&1);}
static int parity(int t){return __builtin_parity(t);}
static int swap2(int k,int i){return ((k>>i)^(k>>(i+1)))&1?k^(3<<i):k;}
static int key(int x,int y){int a=min({x,y,x^y}),c=max({x,y,x^y});need(a>0&&c<4096,"rank");return (a<<12)|(c^a);}
struct Coverage{
    unordered_set<int> planes;bitset<4096> masks;int flags=0;
    void add(int a,int b,int m){
        flags+=m;int code=key(a,b);if(!planes.insert(code).second)return;
        V queue{code};for(size_t j=0;j<queue.size();j++){
            int x=queue[j]>>12,y=queue[j]&4095;masks.set(x);masks.set(y);masks.set(x^y);
            for(int k=0;k<9;k++){
                int c=key(swap2(x,k),swap2(y,k));if(planes.insert(c).second)queue.push_back(c);
            }
        }
    }
    void report(ostream&out)const{
        int bottom=0;
        for(int i=1;i<4096;i++)for(int j=i+1;j<4096;j++)if(j<(i^j)){
            bool weak=true;for(int u:{i,j,i^j})if(!parity(u)&&!masks[u])weak=false;
            bottom+=weak;
        }
        out<<flags<<' '<<planes.size()<<' '<<masks.count()<<' '<<bottom<<'\n';
    }
};
struct Flag{int w;V g;bool done;};
static void verify(istream&src,istream&cosets,istream&summary,ostream&out){
    map<pair<int,int>,Flag> known;need(get(cosets)==14,"size");
    for(int r=0;r<14;r++){
        int id=get(cosets),s=get(cosets),w=get(cosets);V g(9);for(int&v:g)v=get(cosets);
        int gen=get(cosets),rep=get(cosets);need(gen>=0&&gen<=128&&rep>0&&rep<=511,"geometry");
        for(int j=0;j<10*gen+3*rep;j++)get(cosets);
        need(get(summary)==id&&get(summary)==s&&get(summary)==rep,"locator");int gaps=get(summary),n=get(summary);
        need(0<=n&&n<=511,"holes");bitset<512> bad;
        for(int j=0;j<n;j++){int p=get(summary);need(p>0&&p<512&&!bad[p],"slope");bad.set(p);}
        int count=0;for(int i=1;i<512;i++)if(bad[i])for(int j=i+1;j<512;j++)if(j<(i^j)&&bad[j]&&bad[i^j])count++;
        need(count==gaps,"gaps");need(known.emplace(make_pair(id,s),Flag{w,g,!gaps}).second,"duplicate");
    }
    need(get(src)==10&&get(src)==1&&get(src)==1,"shape");int n=get(src),mass=get(src),dual=get(src),one=get(src),bottom=get(src);
    need(n>=2&&n<=37,"triples");Coverage before,after;set<int> seen;
    for(int j=0;j<n;j++){
        int id=get(src);need(id>0&&seen.insert(id).second,"id");V eq(3),c(12),a(9);
        for(int&u:eq){u=get(src);need(0<u&&u<4096&&!parity(u),"relation");}int m=get(src);need(m>0&&m<=379195,"mass");
        for(int&v:c){v=get(src);need(v>=256&&v<512,"column");}
        for(int i=0;i<9;i++){int t=0;for(int k=0;k<12;k++)t|=((c[k]>>i)&1)<<k;
            for(int u:eq)need(!parity(u&t),"equation");
            a[i]=enc(t);
        }
        for(int s=1;s<8;s++){
            V p;for(int z=1;z<8;z++)if(!parity(s&z)){
                int v=0;for(int k=0;k<3;k++)if(z>>k&1)v^=eq[k];p.push_back(v);
            }
            need(p.size()==3&&p[2]==(p[0]^p[1]),"pair");before.add(p[0],p[1],m);
            bool paid=false;
            if(id==26272||id==79007){
                auto it=known.find({id,s});need(it!=known.end()&&it->second.g==a,"anchor basis");int w=it->second.w;
                for(int k=0;k<3;k++)need(parity(w&eq[k])==((s>>k)&1),"syndrome");
                paid=it->second.done;known.erase(it);
            }
            if(!paid)after.add(p[0],p[1],m);
        }
    }
    need(known.empty()&&before.flags==7*mass,"incidences");ostringstream first;before.report(first);
    need(first.str()==to_string(7*mass)+" "+to_string(dual)+" "+to_string(one)+" "+to_string(bottom)+"\n","baseline");
    out<<first.str();after.report(out);string t;need(!(src>>t)&&!(cosets>>t)&&!(summary>>t),"trailing");
}
int main(int argc,char**argv){try{
    need(argc==5,"args");ifstream src(argv[1]),cosets(argv[2]),summary(argv[3]);ofstream out(argv[4]);need(src&&cosets&&summary&&out,"paths");
    verify(src,cosets,summary,out);out.close();need(out.good(),"output");cout<<"INCIDENCE 14"<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
