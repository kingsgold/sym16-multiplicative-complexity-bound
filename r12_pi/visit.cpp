// Rebuild exceptional embeddings and expand each orbit by adjacent swaps.
// No GL(3) order or multinomial weight from the producer is trusted.
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using U=uint64_t;
static void need(bool ok,const char*msg){if(!ok)throw runtime_error(msg);}
static int nextInt(istream&in){int v;need(bool(in>>v),"truncated");return v;}
struct Root{
    V columns;int pairs=0,quads=0;
    explicit Root(istream&in){
        int hot=nextInt(in);need(hot==0||hot==1,"flag");V basis(9);set<int> words;
        for(int &v:basis){v=nextInt(in);need(v>0&&v<65536,"input");}
        for(int i=0;i<512;i++){
            int w=0;for(int j=0;j<9;j++)if(i>>j&1)w^=basis[j];words.insert(w);
        }
        need(words.size()==512&&basis.back()==65535,"rank");
        for(int j=0;j<16;j++){
            int c=0;for(int i=0;i<9;i++)c|=((basis[i]>>j)&1)<<i;
            columns.push_back(c);
        }
        sort(columns.begin(),columns.end());
        for(int i=0,j;i<16;i=j){
            for(j=i+1;j<16&&columns[j]==columns[i];j++){}
            pairs+=(j-i)/2;quads+=(j-i)/4;
        }
    }
    bool matches(int doubles,int four)const{
        // Current exceptions use every available pair, so the allocation
        // of block sizes to each column value is unique up to block order.
        if(pairs<doubles+2*four||quads<four)return false;
        need(pairs==doubles+2*four&&(!four||quads==1),"nonrigid");return true;
    }
};
static array<int,7> span(int a,int b,int c){return {a,b,c,a^b,b^c,c^a,a^b^c};}
static U canon(int a,int b,int c){
    auto v=span(a,b,c);sort(v.begin(),v.end());need(v[0]>0,"triple rank");
    return U(v[0])|(U(v[1])<<12)|(U(v[3])<<24);
}
static int flip(int mask,int i){return ((mask^(mask>>1))>>i&1)?mask^(3<<i):mask;}
static void visit(istream&in,ostream&out,const map<int,Root>&roots,int s,int t,int f){
    need(nextInt(in)==s&&nextInt(in)==t&&nextInt(in)==f,"shape");
    set<int> expected;for(auto &[id,x]:roots)if(x.matches(t,f))expected.insert(id);
    int n=nextInt(in);need(n==int(expected.size()),"count");
    int mass=nextInt(in),dual=nextInt(in),single=nextInt(in),loose=nextInt(in);
    V sizes(12,1),steps;for(int j=s;j<s+t;j++)sizes[j]=2;if(f)sizes.back()=4;
    for(int j=0;j<11;j++)if(sizes[j]==sizes[j+1])steps.push_back(j);
    unordered_set<U> all;unordered_set<int> two;bitset<4096> one;
    for(int k=0;k<n;k++){
        int id=nextInt(in);need(expected.erase(id)==1,"identity");const Root&x=roots.at(id);
        int a=nextInt(in),b=nextInt(in),c=nextInt(in),m=nextInt(in);V packed,cols;
        for(int e:{a,b,c})need(0<e&&e<4096&&!__builtin_parity(e),"anchor");
        for(int j=0;j<12;j++){
            int col=nextInt(in);need(col>=256&&col<512,"column");packed.push_back(col);cols.insert(cols.end(),sizes[j],col);
        }
        sort(cols.begin(),cols.end());need(cols==x.columns,"embedding");
        // Check that the three independent equations cut out exactly the image.
        U seed=canon(a,b,c);bitset<4096> image;
        for(int z=0;z<512;z++){
            int j=0;for(int w=0;w<12;w++)j|=__builtin_parity(z&packed[w])<<w;
            need(!image.test(j)&&!__builtin_parity(j&a)&&!__builtin_parity(j&b)&&!__builtin_parity(j&c),"equations");image.set(j);
        }
        vector<U> queue{seed};need(all.insert(seed).second,"overlap");
        for(size_t j=0;j<queue.size();j++){
            U key=queue[j];int u=key&4095,v=(key>>12)&4095,w=key>>24;
            auto seven=span(u,v,w);
            for(int l:seven){
                one.set(l);
                for(int r:seven)if(l<r&&r<(l^r))two.insert((l<<12)|r);
            }
            for(int z:steps){U dest=canon(flip(u,z),flip(v,z),flip(w,z));if(all.insert(dest).second)queue.push_back(dest);}
        }
        need(int(queue.size())==m,"orbit size");
    }
    need(int(all.size())==mass&&int(two.size())==dual&&int(one.count())==single,"incidence");
    for(int code:two){int p=code>>12,q=code&4095;need(one[p]&&one[q]&&one[p^q],"flag");}
    int bottom=0;for(int p=1;p<4096;p++)for(int q=p+1;q<4096;q++)if(q<(p^q)){
        bool live=true;for(int e:{p,q,p^q})if(!__builtin_parity(e)&&!one[e])live=false;
        bottom+=live;
    }
    need(bottom==loose,"first plane");
    out<<s<<' '<<t<<' '<<f<<' '<<n<<' '<<mass<<' '<<dual<<' '<<single<<' '<<loose<<'\n';
}
int main(int argc,char**argv){try{
    need(argc==4,"args");ifstream src(argv[1]),proof(argv[2]);ofstream out(argv[3]);need(src&&proof&&out,"files");
    int n=nextInt(src);need(n>=7&&n<=155,"population");map<int,Root> roots;
    for(int j=0;j<n;j++){int id=nextInt(src);need(id>0&&!roots.count(id),"id");roots.emplace(id,Root(src));}
    visit(proof,out,roots,8,4,0);visit(proof,out,roots,10,1,1);
    string tail;need(!(src>>tail)&&!(proof>>tail),"trailing");out.close();need(out.good(),"output");cout<<"CLASSIFIED "<<n<<" 2"<<endl;
}catch(exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
