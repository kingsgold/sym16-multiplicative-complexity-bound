// Independent verifier: thresholds on the raw parameters, lowest-pivot spans,
// fixed-left systems for productive exits. No decomposable-vector search.
#include <bits/stdc++.h>
using namespace std;
using W=bitset<256>;using Vec=vector<W>;
static void require(bool x,const char*s){if(!x)throw runtime_error(s);}
static int getn(istream&in){int n;require(bool(in>>n),"truncated");return n;}
static int parity(int a,int b){return __builtin_parity(a&b);}
struct Basis{
    W piv[256];int n=0;
    W rem(W w)const{for(size_t j=w._Find_first();j<256;j=w._Find_next(j))w^=piv[j];return w;}
    bool add(W w){w=rem(w);if(w.none())return false;piv[w._Find_first()]=w;n++;return true;}
};
static W val(const Vec&v,int a){require(a>=0&&a<(1<<v.size()),"index");W u;for(;a;a&=a-1)u^=v[__builtin_ctz(a)];return u;}
static W product(const Vec&v,int a,int b){return val(v,a)&val(v,b);}
struct Invariant{
    Vec v;Basis B,E;
    void give(W w){B.add(w);if(E.add(w))v.push_back(w);}
    bool grow(){
        int m=E.n;require(m<=25,"width");W table[26][26],current[26],mat[256];int stamp[256]={},source[256];
        for(int i=0;i<m;i++)for(int j=0;j<i;j++)table[j][i]=table[i][j]=B.rem(v[i]&v[j]);
        // Every two-plane meets the subspace with its last coefficient zero.
        for(int t=1;t<(1<<(m-1));t++){
            int a=__builtin_ctz(t);
            for(int j=0;j<m;j++){
                W u=(current[j]^=table[a][j]);int mask=1<<j;
                while(u.any()){
                    int bit=u._Find_first();if(stamp[bit]!=t){stamp[bit]=t;mat[bit]=u;source[bit]=mask;break;}
                    u^=mat[bit];mask^=source[bit];
                }
                if(u.none()){
                    W x=product(v,t^(t>>1),mask);
                    if(E.add(x)){require(B.rem(x).none(),"extension");v.push_back(x);return true;}
                }
            }
        }
        return false;
    }
    bool blocked(){while(E.n<B.n)if(!grow())return true;return false;}
};
struct Family{
    int id,word[256],root[65536];set<int> weak;vector<array<int,3>> reps;
    int find(int x){return root[x]==x?x:root[x]=find(root[x]);}
    int u,v;
    Family(istream&in){
        id=getn(in);require(id==92526,"id");int g[8];for(int&x:g){x=getn(in);require(x>0&&x<65536,"row");}
        set<int> unique;
        for(int j=0;j<256;j++){int x=0;for(int t=0;t<8;t++)if(j>>t&1)x^=g[t];word[j]=x;unique.insert(x);}
        require(unique.size()==256&&word[128]==65535,"anchor");
        u=getn(in);v=getn(in);require(0<u&&u<256&&0<v&&v<256&&u!=v,"free factor");
        Invariant y=face(0);W f=product(y.v,u,v);
        require(y.B.rem(f).none()&&y.E.rem(f).any(),"free plane");
        y.give(f);require(y.blocked()&&y.E.n==9,"free closure");
        int n=getn(in);require(n>=0&&n<=127,"weak");
        while(n--){int p=getn(in);require(p>=1&&p<128&&weak.insert(p).second,"slope");}
        iota(root,root+65536,0);int count=getn(in);require(count>=0&&count<=256,"maps");
        set<int> absent;
        for(int l=1;l<256;l++)if(l>=128||weak.count(l))
            for(int k=0;k<256;k++)if(k<(k^l))absent.insert(256*l+k);
        for(int j=0;j<count;j++){
            int t[8],image[256]={};for(int&x:t){x=getn(in);require(x>=1&&x<256,"action");}
            bitset<256> seen;W correction;
            for(int i=0;i<256;i++){
                int z=0;for(int k=0;k<8;k++){z|=parity(i,t[k])<<k;if(i>>k&1)image[i]^=t[k];}
                require(!seen[z]&&__builtin_popcount(word[z])==__builtin_popcount(word[i]),"isometry");seen.set(z);
                correction[i]=f[z]^f[i];
            }
            int shift=0;for(int k=0;k<8;k++)shift|=int(correction[1<<k])<<k;
            require(correction==val(y.v,shift),"free transform");
            for(int x:absent){
                int l=image[x>>8],r=image[x&255]^shift,code=256*l+min(r,r^l);
                require(absent.count(code),"domain");root[find(x)]=find(code);
            }
        }
        map<int,int> sizes;for(int x:absent)sizes[find(x)]++;
        require(getn(in)==int(absent.size())&&getn(in)==int(sizes.size()),"orbits");
        while(!sizes.empty()){
            int a=getn(in),b=getn(in),k=getn(in);require(0<a&&a<256&&b>=256&&b<512&&b<(a^b),"pair");int x=256*a+(b&255);
            require(absent.count(x)&&k>0&&sizes[find(x)]==k,"mass");sizes.erase(find(x));reps.push_back({a,b,k});
        }
    }
    Invariant face(int p)const{
        Invariant z;W input[8],threshold[16];
        for(int i=0;i<256;i++)if(!parity(i,p)){
            for(int j=0;j<8;j++)input[j][i]=i>>j&1;
            for(int j=0;j<__builtin_popcount(word[i]);j++)threshold[j].set(i);
        }
        for(W w:input)z.give(w);
        for(W w:threshold)z.B.add(w);
        require(z.E.n==8-int(p>0),"parameter rank");return z;
    }
};
struct Sheet{Invariant table;W points;unordered_map<W,bool> cache;};
static void negative(const Family &x,int declared){
    Invariant original=x.face(0);original.give(product(original.v,x.u,x.v));map<int,Sheet> sheets;long pairs=0;
    for(auto [p,q,mass]:x.reps){
        if(!sheets.count(p)){
            auto&t=sheets[p];t.table=x.face(p);
            for(int k=0;k<256;k++)if(!parity(k,p))t.points.set(k);
        }
        auto &y=sheets.at(p);Invariant first=original;W h=product(first.v,p,q);
        if(first.B.rem(h).none())continue;
        first.give(h);require(first.blocked(),"one possible");
        require(first.E.n<=13,"width two");int n=1<<first.E.n;Vec pool(n);
        for(int j=1;j<n;j++)pool[j]=pool[j&(j-1)]^first.v[__builtin_ctz(j)];
        unordered_set<W> done;
        for(int a=1;a<n;a++){
            int index=31-__builtin_clz(a);
            for(int b=2<<index;b<n;b++)if(!(b>>index&1)){
                W g=pool[a]&pool[b];W t=y.table.B.rem(g&y.points);
                auto it=y.cache.find(t);
                if(it==y.cache.end()){
                    Invariant section=y.table;section.B.add(g&y.points);
                    it=y.cache.emplace(t,section.blocked()).first;
                }
                if(it->second)continue;
                W key=first.B.rem(g);if(key.none()||!done.insert(key).second)continue;
                Invariant full=first;full.give(g);require(full.blocked(),"two possible");pairs++;
            }
        }
    }
    require(pairs==declared,"second count");
}
static void positive(const Family&x,istream&proof,int count){
    require(count>0&&count<=18,"length");auto s=x.face(0);int cheap=s.B.n;
    for(int i=0;i<count;i++){
        int a=getn(proof),b=getn(proof);W h=product(s.v,a,b);
        require(s.E.rem(h).any(),"dependent");if(!i)require(h==product(s.v,x.u,x.v),"first gate");s.give(h);
    }
    require(s.B.n==s.E.n,"targets");require(s.B.n-cheap==2,"price");
}
int main(int argc,char**argv){try{
    require(argc==4,"args");ifstream in(argv[1]),proof(argv[2]);ofstream out(argv[3]);require(in&&proof&&out,"paths");
    int n=getn(in);require(n==1,"population");set<int> ids;int neg=0,pos=0;
    for(int j=0;j<n;j++){
        Family x(in);int id=getn(proof),decision=getn(proof),count=getn(proof);require(id==x.id&&ids.insert(id).second,"root");
        if(decision==1){negative(x,count);neg++;}
        else if(decision==2){positive(x,proof,count);pos++;}
        else require(decision==0&&count==0,"verdict");
        out<<id<<' '<<decision<<' '<<count<<'\n';
    }
    string tail;require(!(in>>tail)&&!(proof>>tail),"trailing");out.close();require(bool(out),"output");cout<<"VERIFIED "<<n<<' '<<neg<<' '<<pos<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<'\n';return 1;}}
