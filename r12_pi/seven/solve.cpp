#include "view.hpp"
static vector<T> span(const Space& E){
    vector<T> v(1<<E.s.size);for(int i=1;i<int(v.size());i++)v[i]=v[i&(i-1)]^E.rows[bit(i)];return v;
}
static void run(istream&in,ostream&proof,ostream&ledger,int cap){
    int id,g[7],word[128]={},skip,n;in>>id;for(int &v:g)in>>v;
    for(int i=1;i<128;i++)word[i]=word[i&(i-1)]^g[bit(i)];
    in>>n;assert(n==63);for(int i=0;i<n;i++)in>>skip;
    in>>n;for(int i=0;i<7*n;i++)in>>skip;
    int total;in>>total;assert(total==2667);
    in>>n;vector<array<int,3>> reps(n);for(auto &r:reps)for(int &x:r)in>>x;assert(in);
    Budget limit{numeric_limits<clock_t>::max()};View origin;origin.make(0,word);map<int,View> tables;
    int tag=1,tried=0,swept=0,free=0,wide=0,full=0,cuts=0,passes=0;long planes=0;vector<Gate> witness;
    for(auto [p,q,m]:reps){
        tried++;Span d=origin.B;Space first=origin.start;first.apply({p,q});
        if(!d.add(first.rows.back())){free+=m;swept+=m;continue;}
        weights=origin.W;bool one=first.reaches(d,limit);wide=max(wide,first.s.size);
        if(one||wide>12){tag=0;break;}
        if(!tables.count(p))tables[p].make(p,word);
        auto &y=tables.at(p);unordered_set<T,Hash> done;auto v=span(first);
        for(int i=1;i<int(v.size())&&tag==1;i++)for(int j=i+1;j<int(v.size());j++)if(j<(i^j)){
            planes++;T g=v[i]&v[j];if(!y.possible(g,limit))continue;
            T key=d.rem(g);if(!key||!done.insert(key).second)continue;
            if(++full>cap){tag=0;break;}
            weights=origin.W;Span D=d;assert(D.add(g));Space E=first;E.apply({i,j});
            if(E.reaches(D,limit)){witness=move(E.gates);tag=2;break;}
        }
        if(tag!=1)break;
        swept+=m;
    }
    assert(!free);int m=tag==1?full:witness.size();
    for(auto &[p,y]:tables){cuts+=y.live.size();for(auto &[k,v]:y.live)passes+=v;}
    proof<<id<<' '<<tag<<' '<<m;
    for(auto [i,j]:witness)proof<<' '<<i<<' '<<j;
    proof<<endl;
    ledger<<id<<' '<<tag<<' '<<m<<' '<<full<<' '<<n<<' '<<tried<<' '<<swept<<' '<<free<<' '<<wide<<' '<<planes<<' '<<cuts<<' '<<passes<<endl;
    cout<<"ROW "<<id<<' '<<tag<<' '<<full<<endl;
}
int main(int argc,char**argv){assert(argc==5);ifstream in(argv[1]);ofstream proof(argv[2]),ledger(argv[3]);int n;in>>n;
    for(int i=0;i<n;i++)run(in,proof,ledger,stoi(argv[4]));
    string tail;assert(!(in>>tail));proof.close();ledger.close();assert(proof&&ledger);cout<<"END "<<n<<endl;
}
