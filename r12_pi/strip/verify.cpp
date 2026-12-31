// Validate the exact translated parameters, transformations and orbit sizes,
// then replay r06 trees on the 256-point affine tables without references.
#include "../r06_pi/readtree.hpp"
static int get(istream&s){int v;check(bool(s>>v),"truncated");return v;}
static int encode(int v){return (v&1023)+3072*((v>>10)&1)+61440*((v>>11)&1);}
static V cut(const V&y,int p,int side){
    V x;for(int j=0;j<512;j++)if(pc(j&p)%2==side)x.push_back(y[j]);return x;
}
struct Group{
    int n[512];Group(){iota(n,n+512,0);}
    int root(int s){return n[s]==s?s:n[s]=root(n[s]);}
    void join(int a,int b){n[root(a)]=root(b);}
};
static void run(istream&source,istream&geom,istream&tape,ostream&ledger,ostream&summary){
    controls();Exceptions empty;Permission no_refs(empty);
    int total=get(source);check(total>0&&total<=2000,"count");int rows=0,ok=0;long bytes=0;
    check(get(geom)==14,"cosets");map<int,set<int>> covered;
    for(int k=0;k<14;k++){
        int id=get(geom),s=get(geom),w=get(geom);check((id==26272||id==79007)&&s>=1&&s<=7&&covered[id].insert(s).second,"identity");
        check(w>0&&w<4096,"offset");V a(9);for(int&v:a){v=get(geom);check(v>=1&&v<65536,"basis");}
        V y=expand(a);check(y[256]==65535&&count(y.begin(),y.end(),0)==1,"rank");
        for(int&v:y)v^=encode(w);
        check(find(y.begin(),y.end(),0)==y.end()&&demand(y)&&!productive(y,9),"productive shift");
        int ng=get(geom),n=get(geom);check(ng>=0&&ng<=128&&n>=1&&n<=511,"sizes");Group h;
        for(int b=0;b<ng;b++){
            int v=get(geom);check(0<=v&&v<512,"translation");V images(9);for(int&t:images){t=get(geom);check(0<t&&t<512,"generator");}
            V perm=expand(images);bitset<512> used;
            for(int j=0;j<512;j++){
                int l=v;for(int t=0;t<9;t++)l^=(pc(images[t]&j)%2)<<t;
                check(!used[l]&&pc(y[l])==pc(y[j]),"action");used.set(l);h.join(j,perm[j]);
            }
        }
        map<int,int> counts;for(int p=1;p<512;p++)counts[h.root(p)]++;
        check(n==int(counts.size()),"orbit count");set<int> paid;
        for(int r=0;r<n;r++){
            int p=get(geom),m=get(geom),idx=get(geom);check(p>0&&p<512&&counts.count(h.root(p))&&counts.at(h.root(p))==m,"orbit mass");
            counts.erase(h.root(p));check(idx==rows+1,"start");
            for(int b=0;b<2;b++){
                int j=get(source),target=get(source),v=get(source),t=get(source),side=get(source),off=get(source);rows++;
                check(rows==j&&id==target&&v==s&&p==t&&side==b&&off>=0&&off<65536,"input");
                V g(8);for(int&u:g){u=get(source);check(u>=1&&u<=65535,"row");}
                V x=expand(g);check(count(x.begin(),x.end(),0)==1,"dependent");for(int&u:x)u^=off;
                check(x==cut(y,p,side),"section");int mark=tape.get();check(mark==0||mark==1,"root");
                CheckTree tree{tape,no_refs};if(mark){tree.parse(x,3);paid.insert(h.root(p));ok++;}
                check(!tree.refs,"reference");bytes+=1+tree.bytes;
                ledger<<j<<' '<<mark<<' '<<tree.bytes<<' '<<tree.nodes<<' '<<tree.cells<<'\n';
            }
        }
        V miss;for(int p=1;p<512;p++)if(!paid.count(h.root(p)))miss.push_back(p);
        int gaps=0;for(int p:miss)for(int q:miss)if(p<q&&q<(p^q)&&!paid.count(h.root(p^q)))gaps++;
        summary<<id<<' '<<s<<' '<<n<<' '<<gaps<<' '<<miss.size();for(int p:miss)summary<<' '<<p;summary<<'\n';
    }
    check(rows==total,"population");string extra;check(!(source>>extra)&&!(geom>>extra)&&tape.peek()==EOF,"trailing");
    cout<<"ACCEPT "<<ok<<' '<<bytes<<endl;
}
int main(int argc,char**argv){try{
    check(argc==6,"args");ifstream source(argv[1]),geom(argv[2]),tape(argv[3],ios::binary);ofstream ledger(argv[4]),summary(argv[5]);check(source&&geom&&tape&&ledger&&summary,"paths");
    run(source,geom,tape,ledger,summary);ledger.close();summary.close();check(ledger.good()&&summary.good(),"output");
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
