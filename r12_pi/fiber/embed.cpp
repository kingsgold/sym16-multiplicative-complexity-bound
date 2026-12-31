// Check each pullback directly. No orbit computation, no use of the
// generator's choice of slope or of its action on polynomial coefficients.
#include <bits/stdc++.h>
using namespace std;
using Bits=bitset<256>;
static void need(bool ok,const char*why){if(!ok)throw runtime_error(why);}
static int get(istream&f){int x;need(bool(f>>x),"truncated");return x;}
static int dot(int a,int b){return __builtin_parity(a&b);}
static int wt(int x){return __builtin_popcount(x);}
struct Request{int kind,p,q;array<int,256> weight;};
static bool linear(Bits v){
    for(int j=1;j<256;j++)if(v[j]!=(v[j&(j-1)]^v[j&-j]^v[0]))return false;
    return true;
}
static void bind_all(istream&src,istream&status,istream&pairs,istream&proof,ostream&out){
    int n=get(src);need(1<=n&&n<=512,"requests");vector<Request> req(n+1);
    for(int j=1;j<=n;j++){
        int id=get(src),p=get(src),q=get(src);auto&t=req[j];t.p=p;t.q=q;
        need(id>=1&&id<=988&&get(status)==j,"request id");t.kind=get(status);get(status);get(status);
        int x[256];x[0]=get(src);int g[8];for(int &v:g)v=get(src);
        for(int k=0;k<256;k++){if(k)x[k]=x[k&(k-1)]^g[__builtin_ctz(k)];t.weight[k]=wt(x[k]);}
    }
    map<pair<int,int>,array<int,512>> cells;need(get(pairs)==6,"cells");
    for(int j=0;j<6;j++){
        int i=get(pairs),s=get(pairs),w=get(pairs);need(cells.count({i,s})==0&&s>=1&&s<=3&&w>0&&w<4096,"coset");
        auto&x=cells[{i,s}];x[0]=(w&1023)+3072*((w>>10)&1)+61440*((w>>11)&1);
        int g[9];for(int &v:g){v=get(pairs);need(v>0&&v<65536,"basis");}
        for(int k=1;k<512;k++)x[k]=x[k&(k-1)]^g[__builtin_ctz(k)];
    }
    int m=get(pairs);need(m==7436,"pairs");int good=0;
    for(int j=1;j<=m;j++){
        int i=get(pairs),s=get(pairs),p=get(pairs),q=get(pairs),a=get(pairs),b=get(pairs);
        need(cells.count({i,s})&&0<p&&p<q&&q<(p^q)&&q<512&&a>0&&a<b&&b<(a^b)&&b<1024,"exit");
        need(get(proof)==j,"pair id");int k=get(proof);need(0<=k&&k<=n,"locator");
        if(!k){out<<j<<" 0\n";continue;}
        const Request&t=req[k];need(t.kind==1||t.kind==3,"unpaid");const auto&x=cells.at({i,s});
        int map[256],v[8];map[0]=get(proof);need(0<=map[0]&&map[0]<512,"origin");
        for(int&r:v){r=get(proof);need(0<r&&r<512,"column");}
        bitset<512> used;Bits H,G,A;
        for(int r=0;r<256;r++){
            if(r)map[r]=map[r&(r-1)]^v[__builtin_ctz(r)];
            int c=map[r];need(!used[c],"injection");used.set(c);need(wt(x[c])==t.weight[r],"weights");
            H[r]=dot(c,p)&dot(c,q);c|=int(H[r])<<9;
            G[r]=dot(c,a)&dot(c,b);A[r]=dot(r,t.p)&dot(r,t.q);
        }
        need((linear(H)||linear(H^A))&&(linear(G)||linear(G^A)),"pullback");
        good++;out<<j<<' '<<k<<'\n';
    }
    string tail;need(!(src>>tail)&&!(pairs>>tail)&&!(proof>>tail)&&!(status>>tail),"trailing");
    cout<<"BOUND "<<m<<' '<<good<<endl;
}
int main(int argc,char**argv){try{
    need(argc==6,"args");ifstream src(argv[1]),status(argv[2]),pairs(argv[3]),proof(argv[4]);ofstream out(argv[5]);need(src&&status&&pairs&&proof&&out,"paths");
    bind_all(src,status,pairs,proof,out);out.close();need(out.good(),"output");
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
