// Many missing directions: a cap of even forms and an odd-only ticket on
// every member suffice. Recompute all masks; check the linear member of g.
#include <bits/stdc++.h>
#include "mask.hpp"
using Marks=array<int,256>;
struct Child{int id,tag;Key key;};
static int slope(int t,int p){int b=p&-p;if(t&b)t^=p;return (t&(b-1))|((t/(2*b))*b);}
static array<long,3> exits(int p,const Marks&state){
    long dep=0,even=0,odd=0;
    for(int a=1;a<1024;a++){
        int pivot=31-__builtin_clz(a);
        for(int b=2<<pivot;b<1024;b++)if(!(b>>pivot&1)){
            int i=slope(a&511,p),j=slope(b&511,p);
            if(i==0||j==0||i==j){dep++;continue;}
            // An even linear member lifts to a cell with a strong, ordinary
            // conditional or odd receipt. h=p*q still has q odd there.
            bool eligible=false;
            for(int s:{a,b,a^b})if(s<256){
                check(s!=0&&s!=p&&state[s]>=1&&state[s]<=3,"linear lift");
                check(slope(p,s)!=0,"collapsed p");eligible=true;
            }
            if(eligible){even++;continue;}
            check(((i|j)&128)!=0,"odd branch");odd++;
        }
    }
    check(dep+even+odd==174251,"planes");return {dep,even,odd};
}
static void verify(istream&src,istream&proof,ostream&out){
    int m=getn(src);check(m>=90&&m<=92,"eight");set<int> ids;map<Key,int> level;
    for(int j=0;j<m;j++){
        int id=getn(src),h=getn(src),k=getn(src);check(id>0&&ids.insert(id).second&&k>=2&&k<=4,"entry");
        V x=table(src,8);check(h==productive(x,8),"eight hot");Key u=profile(x,0);level[u]=max(level[u],k);
    }
    int n=getn(src);check(0<n&&n<=52,"population");ids.clear();int count=0;
    for(int j=0;j<n;j++){
        int id=getn(src),hot=getn(src);check(id>0&&ids.insert(id).second,"id");V x=table(src,9);check(hot==productive(x,9),"nine hot");
        bitset<256> side;int cnt=getn(src);check(0<=cnt&&cnt<=255,"parallel count");
        for(int u=0;u<cnt;u++){
            int p=getn(src),q=getn(src);check(0<p&&p<256&&0<q&&q<256&&!side[q],"slope");
            V rows(9);for(int&v:rows){v=getn(src);check(v>0&&v<512,"map");}
            V transform=expand(rows);check(transform[p]==q,"transfer");
            bitset<512> seen;V cut;
            for(int k=0;k<512;k++){
                int t=0;for(int f=0;f<9;f++)t|=__builtin_parity(rows[f]&k)<<f;
                check(!seen[t]&&pc(x[t])==pc(x[k]),"action");seen.set(t);
                if(__builtin_parity(q&k))cut.push_back(x[k]);
            }
            check(cut.size()==256&&!productive(cut,8),"parallel hot");side.set(q);
        }
        check(getn(proof)==id,"identity");int win=getn(proof);check(win==0||win==1,"verdict");
        Marks state{};array<bool,512> direct{};V need;int missing=0;
        for(int p=1;p<256;p++){
            auto it=level.find(profile(x,p));int k=it==level.end()?1:it->second;
            if(side[p])k=1;
            check(getn(proof)==k,"eligibility");state[p]=k;direct[p]=k==1;
            if(k>=3)need.push_back(p);
            missing+=k==4;
        }
        long first=0,dep=0,even=0,odd=0;
        if(win){
            check(!hot&&!missing,"unsupported");polar_guard(x,direct);
            for(int p=1;p<512;p++)for(int q=p+1;q<512;q++)if(q<(p^q)){
                bool ordinary=false;for(int s:{p,q,p^q})if(s<256&&state[s]<=2)ordinary=true;
                if(ordinary)continue;
                check(p<256&&state[p]==3&&q>=256,"cap");first++;
            }
            check(first==128*long(need.size()),"first planes");
            for(int p:need){
                // Every possible odd q remains odd after each even cut s.
                for(int s:need)if(s!=p)for(int q=256;q<512;q++)check(slope(q,s)>=128,"odd lift");
                auto t=exits(p,state);dep+=t[0];even+=t[1];odd+=t[2];
            }
            count++;
        }
        for(long k:{long(need.size()),long(missing),first,dep,even,odd})check(getn(proof)==k,"mass");
        out<<id<<' '<<win<<' '<<need.size()<<' '<<missing<<' '<<first<<' '<<dep<<' '<<even<<' '<<odd<<'\n';
    }
    string tail;check(!(src>>tail)&&!(proof>>tail),"trailing");cout<<"QUALIFIED "<<n<<' '<<count<<endl;
}
int main(int argc,char**argv){try{
    check(argc==4,"args");ifstream src(argv[1]),proof(argv[2]);ofstream out(argv[3]);check(src&&proof&&out,"paths");
    verify(src,proof,out);out.close();check(out.good(),"output");
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
