// Check direct and conditional masks separately. Use actual 512-point
// spectra and the independent degree-three support verifier from r06.
#include <bits/stdc++.h>
#define main historical_catalog
#include "../r05_pi/review.cpp"
#undef main
#include "../r06_pi/polar.hpp"
using Key=array<array<int,17>,17>;
static Key profile(const V &x,int p){
    Key u{};int n=0;
    for(int j=0;j<int(x.size());j++)if(!__builtin_parity(j&p)){
        int word=x[j],w=pc(word);n++;u[16][w]++;
        for(;word;word&=word-1)u[__builtin_ctz(word)][w]++;
    }
    check(n==256,"section");sort(u.begin(),u.begin()+16);return u;
}
static int getn(istream&in){int n;check(bool(in>>n),"truncated");return n;}
static V table(istream&in,int d){
    V g;for(int j=0;j<d;j++){int v=getn(in);check(v>0&&v<=65535,"row");g.push_back(v);}
    V x=expand(g);check(g.back()==65535&&count(x.begin(),x.end(),0)==1,"basis");return x;
}
int main(int argc,char**argv){try{
    check(argc==4,"args");ifstream src(argv[1]),proof(argv[2]);ofstream out(argv[3]);check(src&&proof&&out,"paths");
    int m=getn(src);check(m==92,"eight");set<Key> weak,missing;set<int> ids;
    for(int i=0;i<m;i++){
        int id=getn(src),hot=getn(src),opt=getn(src);check(id>0&&ids.insert(id).second&&0<=opt&&opt<=1,"entry");
        V x=table(src,8);check(hot==productive(x,8),"hot");Key k=profile(x,0);weak.insert(k);if(!opt)missing.insert(k);
    }
    int n=getn(src);check(n==155,"nine");ids.clear();int promoted=0;
    for(int i=0;i<n;i++){
        int id=getn(src),hot=getn(src);check(id>0&&ids.insert(id).second,"root");V x=table(src,9);check(hot==productive(x,9),"hot");
        array<int,256> bonus{};int count=getn(src);check(count>=0&&count<=255,"scope");
        for(int b=0;b<count;b++){
            int p=getn(src),q=getn(src),kind=getn(src);check(p>=1&&p<=255&&q>=1&&q<=255&&!bonus[q]&&(kind==1||kind==2),"lift");
            V rows;for(int j=0;j<9;j++){int t=getn(src);check(t>=1&&t<=511,"map");rows.push_back(t);}
            V perm=expand(rows);check(perm[p]==q,"slope");bitset<512> seen;V affine;
            for(int j=0;j<512;j++){
                int t=0;for(int k=0;k<9;k++)t|=__builtin_parity(rows[k]&j)<<k;
                check(!seen[t]&&pc(x[t])==pc(x[j]),"action");seen.set(t);
                if(__builtin_parity(j&q))affine.push_back(x[j]);
            }
            check(affine.size()==256&&kind==1+int(productive(affine,8)),"side type");bonus[q]=kind;
        }
        int key=getn(proof),ok=getn(proof);check(id==key&&(ok==0||ok==1),"record");
        array<bool,512> paid{};int strong=0,conditional=0,other=0;
        for(int p=1;p<256;p++){
            Key t=profile(x,p);int mark=!weak.count(t)?1:!missing.count(t)?2:3;
            if(bonus[p])mark=min(mark,bonus[p]);
            check(getn(proof)==mark,"receipt");paid[p]=mark==1;strong+=mark==1;conditional+=mark==2;other+=mark==3;
        }
        if(ok){check(!hot&&!other,"unsupported");polar_guard(x,paid);promoted++;}
        out<<key<<' '<<ok<<' '<<strong<<' '<<conditional<<' '<<other<<'\n';
    }
    string tail;check(!(src>>tail)&&!(proof>>tail),"trailing");out.close();check(bool(out),"output");
    cout<<"ACCEPT "<<n<<' '<<promoted<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
