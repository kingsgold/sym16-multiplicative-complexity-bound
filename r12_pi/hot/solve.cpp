// Lift only product planes that remain possible on the projected K. Instead
// of iterating Gr(2,K) directly, split off the kernel of K -> K|Y.
#include "view.hpp"
struct Projection{
    vector<int> kernel{0},image{0};
    Projection(const Space&k,const T&points){
        T pivot[256];int tag[256]={};
        for(int i=0;i<k.s.size;i++){
            T row=k.rows[i]&points;int mask=1<<i;
            while(row){
                int bit=top(row);if(!tag[bit]){tag[bit]=mask;pivot[bit]=row;break;}
                row^=pivot[bit];mask^=tag[bit];
            }
            auto &dest=row?image:kernel;int old=dest.size();
            for(int j=0;j<old;j++)dest.push_back(dest[j]^mask);
        }
        assert(kernel.size()*image.size()==(1u<<k.s.size));
    }
};
static long mass(long n){return (n-1)*(n-2)/6;}
static void run(istream&in,ostream&out,ostream&log,int cap){
    int id,g[8],word[256]={},skip,n;in>>id;for(int&x:g)in>>x;
    for(int t=1;t<256;t++)word[t]=word[t&(t-1)]^g[bit(t)];
    int u,v0;in>>u>>v0;in>>n;while(n--)in>>skip;
    in>>n;for(int j=0;j<8*n;j++)in>>skip;
    int total;in>>total>>n;vector<array<int,3>> reps(n);for(auto&r:reps)for(int&x:r)in>>x;assert(in&&n>0);
    View full;full.make(0,word);map<int,View> sheets;Budget limit{numeric_limits<clock_t>::max()};
    full.start.apply({u,v0});weights=full.W;assert(!full.B.rem(full.start.rows.back()));
    assert(!full.start.reaches(full.B,limit)&&full.start.s.size==9);
    int tag=1,firsts=0,second=0,wide=0,swept=0,free=0,maxrank=0;vector<Gate> witness;
    long original=0,reduced=0,lifted=0,dependent=0,possible=0;
    for(auto [p,q,multiplicity]:reps){
        firsts++;Space first=full.start;Span D=full.B;
        T h=first.value(p)&first.value(q);
        if(!D.add(h)){
            assert(!first.s.rem(h)); // the initial free space was closed
            swept+=multiplicity;free+=multiplicity;continue;
        }
        first.apply({p,q});
        if(!sheets.count(p)){
            sheets[p].make(p,word);
        }
        View& y=sheets.at(p);weights=full.W;bool can=first.reaches(D,limit);assert(!can);
        wide=max(wide,first.s.size);if(wide>13){tag=0;break;}
        Projection proj(first,y.points);const auto &a=proj.image,&b=proj.kernel;
        maxrank=max(maxrank,bit(a.size()));int count=1<<first.s.size;
        original+=mass(count);dependent+=mass(count)-mass(a.size())*long(b.size()*b.size());
        vector<T> v(count);for(int i=1;i<count;i++)v[i]=v[i&(i-1)]^first.rows[bit(i)];
        unordered_set<T,Hash> tested;
        if(y.possible(T{},limit)){
            // This particular seven-cell has no unconditional obstruction.
            // Include all dependent projections rather than assuming it does.
            for(int i=1;tag==1&&i<count;i++)for(int j=i+1;j<count;j++)if(j<(i^j)){
                T r=v[i]&y.points,s=v[j]&y.points;
                if(r&&s&&!(r==s))continue;
                T g=v[i]&v[j],key=D.rem(g);lifted++;
                if(!key||!tested.insert(key).second)continue;
                if(++second>cap){tag=0;break;}
                weights=full.W;Span B=D;assert(B.add(g));Space E=first;E.apply({i,j});
                if(E.reaches(B,limit)){witness=move(E.gates);tag=2;break;}
            }
        }
        for(size_t i=1;tag==1&&i<a.size();i++)for(size_t j=i+1;tag==1&&j<a.size();j++)if(j<(i^j)){
            reduced++;if(!y.possible(v[a[i]]&v[a[j]],limit))continue;
            possible++;
            for(int s:b){
                if(tag!=1)break;
                for(int t:b){
                    int l=a[i]^s,r=a[j]^t;T g=v[l]&v[r];lifted++;
                    T key=D.rem(g);if(!key||!tested.insert(key).second)continue;
                    if(++second>cap){tag=0;break;}
                    weights=full.W;Span B=D;assert(B.add(g));Space E=first;E.apply({l,r});
                    if(E.reaches(B,limit)){witness=move(E.gates);tag=2;break;}
                }
            }
        }
        if(tag!=1)break;
        swept+=multiplicity;
    }
    int cuts=0,through=0;
    for(auto &[p,y]:sheets){cuts+=y.live.size();for(auto &e:y.live)through+=e.second;}
    int requested=tag==1?second:tag==2?witness.size():0;
    out<<id<<' '<<tag<<' '<<requested;for(auto [a,b]:witness)out<<' '<<a<<' '<<b;out<<endl;
    log<<id<<' '<<tag<<' '<<requested<<' '<<total<<' '<<n<<' '<<firsts<<' '<<wide<<' '<<original<<' '<<cuts<<' '<<through<<' '<<second<<' '<<swept<<' '<<free<<' '<<maxrank<<' '<<reduced<<' '<<possible<<' '<<lifted<<' '<<dependent<<endl;
    cout<<"ROW "<<id<<' '<<tag<<' '<<cuts<<' '<<second<<endl;
}
int main(int argc,char**argv){assert(argc==5);ifstream in(argv[1]);ofstream cert(argv[2]),log(argv[3]);int n;in>>n;
    for(int i=0;i<n;i++)run(in,cert,log,stoi(argv[4]));
    string x;assert(!(in>>x));cert.close();log.close();assert(cert&&log);cout<<"FINISHED "<<n<<endl;
}
