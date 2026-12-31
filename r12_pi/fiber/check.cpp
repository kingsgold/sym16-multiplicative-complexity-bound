// Independent check of eight-dimensional permissions.  The 8D input
// is the actual affine sheet, including its offset.  Not a hot flag.
#include "invariant.hpp"
struct Sheet{
    int wt[256];
    explicit Sheet(istream&src){
        int c=getn(src);require(0<=c&&c<65536,"offset");int g[8];
        for(int&v:g){v=getn(src);require(0<v&&v<65536,"row");}
        set<int> words;
        for(int j=0;j<256;j++){
            int x=c;for(int k=0;k<8;k++)if(j>>k&1)x^=g[k];
            wt[j]=__builtin_popcount(x);words.insert(x);
        }
        require(words.size()==256,"rank");
    }
    Invariant view(int p,int b)const{
        Invariant y;W in[8],out[16];int c=b?(p&-p):0;
        for(int j=0;j<256;j++)if(parity(j,p)==b){
            for(int k=0;k<8;k++)in[k][j]=(j^c)>>k&1;
            for(int k=1;k<=16;k++)if((wt[j]>=k)!=(wt[c]>=k))out[k-1].set(j);
        }
        for(auto w:in)y.give(w);
        for(auto w:out)y.B.add(w);
        require(y.E.n==8-int(p!=0),"view");return y;
    }
};
struct Test{
    int zero;Invariant tab;W mask;unordered_map<W,bool> seen;
    Test(const Sheet&x,int p,int b):zero(b?(p&-p):0),tab(x.view(p,b)){
        for(int j=0;j<256;j++)if(parity(p,j)==b)mask.set(j);
    }
    bool blocked(W g){
        W cut=tab.B.rem((g[zero]?~g:g)&mask);
        auto it=seen.find(cut);
        if(it!=seen.end())return it->second;
        Invariant z=tab;z.B.add(cut);bool result=z.blocked();
        seen.emplace(cut,result);return result;
    }
};
static int qualify(const Sheet&x,Invariant z,int p,int q,int cost){
    require(z.blocked()&&z.E.n<=12,"first");
    int n=1<<z.E.n;Vec w(n);for(int i=1;i<n;i++)w[i]=w[i&(i-1)]^z.v[__builtin_ctz(i)];
    // All six restrictions use the two operand slopes. The generator
    // builds full truth columns at the highest pivot, this reader uses
    // facets and solves for one right operand at a time.
    vector<Test> cuts;cuts.reserve(6);
    for(int b:{1,0})for(int f:{p^q,q,p})cuts.emplace_back(x,f,b);
    unordered_set<W> tested;long planes=0;
    for(int i=1;i<n;i++){
        int k=31-__builtin_clz(i);
        for(int j=2<<k;j<n;j++)if(!(j>>k&1)){
            ++planes;W g=w[i]&w[j];bool eliminated=false;
            for(auto &y:cuts)if(y.blocked(g)){eliminated=true;break;}
            if(eliminated)continue;
            W key=z.B.rem(g);if(key.none()||!tested.insert(key).second)continue;
            Invariant full=z;full.give(g);require(full.blocked(),"attained");
        }
    }
    require(planes==long(n-1)*(n-2)/6&&int(tested.size())==cost,"extensions");
    return z.E.n;
}
static void verify(istream&in,istream&proof,ostream&out){
    int n=getn(in);require(1<=n&&n<=512,"population");int good=0,found=0,free=0;set<array<int,3>> seen;
    for(int j=1;j<=n;j++){
        int id=getn(in),p=getn(in),q=getn(in);
        require(0<id&&id<=988&&0<p&&p<q&&q<(p^q)&&q<256&&seen.insert({id,p,q}).second,"plane");
        Sheet x(in);require(getn(proof)==j,"index");int k=getn(proof),m=getn(proof);require(m>=0,"cost");
        Invariant z=x.view(0,0);W h=product(z.v,p,q);bool paid=z.B.rem(h).any();int price=z.B.n;z.give(h);
        int width=0;
        if(k==1){require(paid,"first price");width=qualify(x,z,p,q,m);good++;}
        else if(k==2){
            require(paid&&m>=1&&m<=19,"gates");require(getn(proof)==p&&getn(proof)==q,"entry");
            for(int t=1;t<m;t++){
                int u=getn(proof),v=getn(proof);W g=product(z.v,u,v);
                require(z.E.rem(g).any(),"dependence");z.give(g);
            }
            require(z.E.n==z.B.n&&z.B.n-price<=2,"targets");width=z.B.n-price;found++;
        }else if(k==3){require(!paid&&!m,"not free");free++;}
        else require(k==0&&!m,"unknown");
        out<<j<<' '<<k<<' '<<m<<' '<<width<<'\n';
    }
    string t;require(!(in>>t)&&!(proof>>t),"trailing");
    cout<<"CHECKED "<<n<<' '<<good<<' '<<found<<' '<<free<<endl;
}
int main(int argc,char**argv){try{
    require(argc==4,"args");ifstream in(argv[1]),proof(argv[2]);ofstream out(argv[3]);require(in&&proof&&out,"paths");
    verify(in,proof,out);out.close();require(out.good(),"write");
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
