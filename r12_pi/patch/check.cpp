// Dimension 8 affine sheets: raw 16-bit codewords, threshold differences,
// and an independent walk over ALL first-product planes.
#include "invariant.hpp"
struct Sheet{
    int id,wt[256],root[65536],covered=0,left=0;vector<array<int,3>> reps;
    int find(int x){return x==root[x]?x:root[x]=find(root[x]);}
    static int pair_id(int a,int b){int m=min({a,b,a^b});return 256*m+(m^max({a,b,a^b}));}
    Sheet(istream&in,istream&cuts){
        id=getn(in);int c=getn(in);require(id>0&&c>=0&&c<65536,"key");
        int g[8];for(int&v:g){v=getn(in);require(v>0&&v<=65535,"row");}
        set<int> words;for(int j=0;j<256;j++){
            int t=c;for(int k=0;k<8;k++)if(j>>k&1)t^=g[k];
            wt[j]=__builtin_popcount(t);words.insert(t);
        }
        require(words.size()==256,"rank");
        require(getn(cuts)==id,"sheets");bitset<256> paid;
        for(int p=1;p<256;p++){int v=getn(cuts);require(v>=0&&v<=2,"cut");paid[p]=v!=0;covered+=v!=0;}
        iota(root,root+65536,0);
        int n=getn(in);require(n>0&&n<=256,"maps");
        for(int j=0;j<n;j++){
            int t[8],v[256]={};for(int &u:t){u=getn(in);require(u>0&&u<256,"linear");}
            int offset=getn(in);require(0<=offset&&offset<256,"offset");bitset<256> used;
            for(int i=0;i<256;i++){
                int z=offset;
                for(int k=0;k<8;k++){z^=parity(i,t[k])<<k;if(i>>k&1)v[i]^=t[k];}
                require(!used[z]&&wt[i]==wt[z],"isometry");used.set(z);
            }
            for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if(b<(a^b))root[find(a*256+b)]=find(pair_id(v[a],v[b]));
        }
        map<int,int> sizes;set<int> skip;
        for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if(b<(a^b)){
            int key=find(a*256+b);sizes[key]++;
            if(paid[a]||paid[b]||paid[a^b])skip.insert(key);
        }
        for(int key:skip)sizes.erase(key);
        for(auto [t,v]:sizes)left+=v;
        require(getn(in)==int(sizes.size()),"orbits");
        while(!sizes.empty()){
            int a=getn(in),b=getn(in),k=getn(in);require(a>0&&b>0&&a<256&&b<256&&a!=b,"plane");int t=find(pair_id(a,b));
            require(sizes.count(t)&&k==sizes.at(t),"mass");sizes.erase(t);reps.push_back({a,b,k});
        }
    }
    Invariant view(int p)const{
        Invariant y;W in[8],out[16];
        for(int j=0;j<256;j++)if(!parity(j,p)){
            for(int k=0;k<8;k++)in[k][j]=j>>k&1;
            for(int k=1;k<=16;k++)if((wt[j]>=k)!=(wt[0]>=k))out[k-1].set(j);
        }
        for(auto z:in)y.give(z);
        for(auto z:out)y.B.add(z);
        require(y.E.n==8-int(p!=0),"view");return y;
    }
};
struct Cache{Invariant tab;W mask;unordered_map<W,bool> seen;};
static void qualify(const Sheet&x,long declared){
    map<int,Cache> tables;Invariant original=x.view(0);long pairs=0;
    for(auto [p,q,m]:x.reps){
        W h=product(original.v,p,q);require(original.B.rem(h).any(),"first price");
        Invariant z=original;z.give(h);require(z.blocked()&&z.E.n<=12,"first");
        int n=1<<z.E.n;Vec words(n);for(int i=1;i<n;i++)words[i]=words[i&(i-1)]^z.v[__builtin_ctz(i)];
        auto &y=tables[p];if(y.mask.none()){y.tab=x.view(p);for(int j=0;j<256;j++)if(!parity(j,p))y.mask.set(j);}
        unordered_set<W> tried;
        for(int i=1;i<n;i++){
            int k=31-__builtin_clz(i);
            for(int j=2<<k;j<n;j++)if(!(j>>k&1)){
                W g=words[i]&words[j],cut=y.tab.B.rem(g&y.mask);
                auto t=y.seen.find(cut);
                if(t==y.seen.end()){
                    Invariant small=y.tab;small.B.add(cut);t=y.seen.emplace(cut,small.blocked()).first;
                }
                if(t->second)continue;
                W key=z.B.rem(g);if(key.none()||!tried.insert(key).second)continue;
                Invariant full=z;full.give(g);require(full.blocked(),"attained");pairs++;
            }
        }
    }
    require(pairs==declared,"pairs");
}
static void attain(const Sheet&x,istream&proof,int m){
    Invariant y=x.view(0);int before=y.B.n;require(1<=m&&m<=18,"length");
    for(int i=0;i<m;i++){
        int a=getn(proof),b=getn(proof);W t=product(y.v,a,b);
        require(y.E.rem(t).any()&&(i||y.B.rem(t).any()),"paid");y.give(t);
    }
    require(y.B.n-y.E.n==0&&y.B.n-before==2,"goals");
}
int main(int argc,char**argv){try{
    require(argc==5,"args");ifstream in(argv[1]),cuts(argv[2]),proof(argv[3]);ofstream out(argv[4]);require(in&&cuts&&proof&&out,"paths");
    int n=getn(in);require(1<=n&&n<=64,"population");set<int> seen;int good=0,wit=0;
    for(int j=0;j<n;j++){
        Sheet x(in,cuts);int id=getn(proof),tag=getn(proof),k=getn(proof);
        require(id==x.id&&seen.insert(id).second,"label");
        if(tag==1){require(k>=0,"size");qualify(x,k);good++;}
        else if(tag==2){attain(x,proof,k);wit++;}
        else require(tag==0&&!k,"verdict");
        out<<id<<' '<<tag<<' '<<k<<' '<<x.covered<<' '<<x.left<<' '<<x.reps.size()<<'\n';
    }
    string tail;require(!(proof>>tail)&&!(in>>tail)&&!(cuts>>tail),"trailing");out.close();require(out.good(),"write");
    cout<<"VERIFIED "<<n<<' '<<good<<' '<<wit<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
