#include "space.hpp"
struct Cut{
    Space initial;Span B,W;T active;int root;unordered_map<T,bool,Hash> live;
    void make(int p,int side,const int *word){
        T cells[17],vars[8];root=side?(p&-p):0;
        for(int i=0;i<256;i++)if(__builtin_parity(p&i)==side&&i!=root){
            active.set(i);cells[__builtin_popcount(word[i])].set(i);
            for(int v=i^root;v;v&=v-1)vars[bit(v)].set(i);
        }
        for(T x:vars)if(B.add(x))initial.append(x);
        for(int k=0;k<17;k++)if(k!=__builtin_popcount(word[root])){B.add(cells[k]);W.add(cells[k]);}
        assert(initial.s.size==8-int(p!=0));
    }
    bool possible(T g,Budget&budget){
        g=(g.x[root/64]>>(root%64)&1)?((g&active)^active):(g&active);
        T key=B.rem(g);auto pos=live.find(key);
        if(pos!=live.end())return pos->second;
        Space E=initial;Span D=B;D.add(key);weights=W;
        bool ok=E.reaches(D,budget);live.emplace(key,ok);return ok;
    }
};
static void attempt(istream&in,istream&uses,ostream&out,ostream&log,int j,int cap,vector<bool>&done){
    int id,p,q,x[256],g[8];in>>id>>p>>q>>x[0];for(int&t:g)in>>t;
    for(int i=1;i<256;i++)x[i]=x[i&(i-1)]^g[bit(i)];
    int n;uses>>n;assert(in&&uses&&n>0);vector<int> cover(n);int need=0;
    for(int&v:cover){uses>>v;assert(uses&&0<=v&&v<int(done.size()));need+=!done[v];}
    int tag=0,width=0,full=0,planes=0,queries=0,live=0;
    vector<Gate> witness;
    if(need){
        Cut X;X.make(0,0,x);Space K=X.initial;Span D=X.B;K.apply({p,q});
        Budget limit{numeric_limits<clock_t>::max()};weights=X.W;
        if(!D.add(K.rows.back()))tag=3;
        else if(K.reaches(D,limit)){tag=2;witness=K.gates;}
        else if((width=K.s.size)<=12){
            vector<Cut> views(6);int count=0;
            for(int f:{p,q,p^q})for(int b=0;b<=1;b++)views[count++].make(f,b,x);
            int m=1<<width;vector<T> words(m);for(int t=1;t<m;t++)words[t]=words[t&(t-1)]^K.rows[bit(t)];
            unordered_set<T,Hash> checked;tag=1;
            for(int a=1;a<m&&tag==1;a++)for(int b=a+1;b<m;b++)if(b<(a^b)){
                planes++;T z=words[a]&words[b];bool kill=false;
                for(Cut&v:views)if(!v.possible(z,limit)){kill=true;break;}
                if(kill)continue;
                T key=D.rem(z);if(!key||!checked.insert(key).second)continue;
                if(++full>cap){tag=0;break;}
                weights=X.W;Span plus=D;assert(plus.add(z));Space E=K;E.apply({a,b});
                if(E.reaches(plus,limit)){tag=2;witness=move(E.gates);break;}
            }
            for(const Cut&v:views){queries+=v.live.size();for(auto &e:v.live)live+=e.second;}
        }
    }
    if(tag==1||tag==3)for(int v:cover)done[v]=true;
    int k=tag==1?full:witness.size();out<<j<<' '<<tag<<' '<<k;
    for(auto [a,b]:witness)out<<' '<<a<<' '<<b;
    out<<endl;
    log<<j<<' '<<tag<<' '<<k<<' '<<need<<' '<<width<<' '<<planes<<' '<<queries<<' '<<live<<' '<<full<<endl;
    if(need)cout<<"ROW "<<j<<' '<<tag<<' '<<need<<' '<<full<<endl;
}
int main(int argc,char**argv){
    assert(argc==6);ifstream in(argv[1]),uses(argv[2]);ofstream proof(argv[3]),ledger(argv[4]);
    int n,m;in>>n;uses>>m;assert(m==7436&&n>0);vector<bool> done(m);
    for(int j=1;j<=n;j++)attempt(in,uses,proof,ledger,j,stoi(argv[5]),done);
    string junk;assert(!(uses>>junk)&&!(in>>junk));proof.close();ledger.close();assert(proof&&ledger);
    cout<<"END "<<n<<' '<<count(done.begin(),done.end(),true)<<endl;
}
