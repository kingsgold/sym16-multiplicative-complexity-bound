// Two exceptional nine-cells in the (8,4) endpoint. For each of their
// seven parent syndromes, verify the first barrier and the lift alternative.
#include <bits/stdc++.h>
#include "mask.hpp"
using Pair=pair<int,int>;
static int take(istream&in){int a;check(bool(in>>a),"truncated");return a;}
static int unpack(int w){int t=w&255;for(int j=0;j<4;j++)if(w>>(8+j)&1)t|=3<<(8+2*j);return t;}
// Interpolate from coefficients of degrees 0..3, then impose all other
// evaluations. Instead of a full vector Mobius transform, eliminate the
// resulting equations on weight values, lowest pivot first.
static set<V> supports(const V&x,int d){
    int n=x.size(),present=0;V coeff(n),low,eq(17);
    for(int j=0;j<n;j++){
        int t=1<<pc(x[j]);present|=t;
        for(int i:low)if((i&j)==i)t^=coeff[i];
        if(pc(j)<=3){low.push_back(j);coeff[j]=t;}
        else while(t){int a=__builtin_ctz(t);if(!eq[a]){eq[a]=t;break;}t^=eq[a];}
    }
    V free;for(int i=0;i<17;i++)if(!eq[i]&&(present>>i&1))free.push_back(1<<i);
    set<V> spaces;
    for(int f:expand(free)){
        for(int i=16;i>=0;i--)if(pc(f&eq[i])&1)f|=1<<i;
        int degree=0;for(int j:low)if(pc(f&coeff[j])&1)degree=max(degree,pc(j));
        if(degree<2)continue;
        V basis,piv(d);for(int i:low)if(pc(i)==degree-1){
            int u=0;for(int j=1;j<n;j*=2)if(!(i&j)&&(pc(f&coeff[i|j])&1))u|=j;
            while(u){int b=__builtin_ctz(u);if(!piv[b]){basis.push_back(u);piv[b]=u;break;}u^=piv[b];}
        }
        if((degree==2&&basis.size()==4)||(degree==3&&basis.size()==3)){
            auto z=expand(basis);sort(z.begin(),z.end());z[0]=degree;spaces.insert(z);
        }
    }
    return spaces;
}
static V columns(const V&g){V v(16);for(int j=0;j<16;j++)for(int k=0;k<int(g.size());k++)v[j]|=((g[k]>>j)&1)<<k;sort(v.begin(),v.end());return v;}
static void verify(istream&in,istream&proof,ostream&out){
    check(take(in)==92,"population");set<Key> weak,unpaid;set<int> seen;
    for(int j=0;j<92;j++){
        int id=take(in),k=take(in);check(id>0&&seen.insert(id).second&&(k==0||k==1),"lower row");
        V x=table(in,8);Key v=profile(x,0);weak.insert(v);if(!k)unpaid.insert(v);
    }
    check(take(in)==2,"exceptions");int mass=0;
    for(int want:{108731,108866}){
        int id=take(in);check(id==want,"child");V g(9),eq(3),cols(12);
        for(int&v:g){v=take(in);check(v>0&&v<65536,"basis row");}
        for(int&v:eq){v=take(in);check(v>0&&v<4096&&!(pc(v)&1)&&(v>>8==0||v>>8==15),"double block");}
        V relations=expand(eq);check(count(relations.begin(),relations.end(),0)==1,"equation rank");
        int num=take(in);check(num==210,"mass");mass+=num;
        for(int&v:cols){v=take(in);check(v>=256&&v<512,"column");}
        V packed(9),basis(9);for(int k=0;k<9;k++){
            for(int t=0;t<12;t++)packed[k]|=((cols[t]>>k)&1)<<t;
            basis[k]=unpack(packed[k]);
        }
        check(columns(g)==columns(basis)&&g.back()==65535,"embedding");
        V cube=expand(packed),x=expand(basis);check(count(cube.begin(),cube.end(),0)==1&&cube[256]==4095&&!productive(x,9),"nine rank");
        for(int w:cube)for(int t:eq)check(!(pc(w&t)&1),"restriction");
        check(take(proof)==id,"identity");bitset<512> direct;int q=0;
        for(int j=1;j<256;j++){
            Key key=profile(x,j);check(!unpaid.count(key),"missing");direct[j]=!weak.count(key);
            check(take(proof)==(direct[j]?1:2),"mask");q+=!direct[j];
        }
        // A projected affine product may use any strong member of the plane.
        // Without one, only planes inside a critical support lack a ticket.
        set<Pair> bad;for(auto v:supports(x,9)){
            v[0]=0;for(int a:v)for(int b:v)if(0<a&&a<b&&b<(a^b)&&!direct[a]&&!direct[b]&&!direct[a^b])bad.emplace(a,b);
        }
        check(take(proof)==int(bad.size()),"plane count");set<int> risk;
        for(auto [a,b]:bad){
            check(take(proof)==a&&take(proof)==b,"plane");
            for(int s:{a,b,a^b}){check(s>0&&s<256,"odd risk");risk.insert(s);}
        }
        // Every linear lift of a risk slope combines exactly two doubled
        // blocks. No relation of a weak child can have this property.
        V masks=expand(cols);int lifts=0;
        for(int s:risk){int n=0;for(int w=1;w<4096;w++)if(masks[w]==s){
            check(!(pc(w)&1)&&pc(w>>8)==2,"lift");n++;
        }check(n==8,"fibre");lifts+=n;}
        check(take(proof)==lifts,"lift total");
        // Check all nonzero cosets. Representatives may have any component
        // in the chosen child. The new coordinate x8 vanishes on that child.
        check(take(proof)==7,"parents");set<int> syndromes;int ncrit=0;
        for(int j=0;j<7;j++){
            int w=take(proof);check(w>0&&w<4096,"extension");int z=0;
            for(int k=0;k<3;k++)z|=(pc(w&eq[k])&1)<<k;
            check(z&&syndromes.insert(z).second,"syndrome");
            V b=basis;b.insert(b.begin()+8,unpack(w));V X=expand(b);
            check(count(X.begin(),X.end(),0)==1&&X[512]==65535&&!productive(X,10),"ten rank");
            for(int k=0;k<512;k++)check(X[(k&255)+2*(k&256)]==x[k],"parent section");
            auto crit=supports(X,10);check(take(proof)==int(crit.size()),"supports");
            for(const V&v:crit){
                check(find(v.begin()+1,v.end(),256)==v.end(),"unsafe");
                for(int t:v)check(take(proof)==t,"support vector");
                ncrit++;
            }
        }
        out<<id<<' '<<num<<' '<<q<<' '<<bad.size()<<' '<<risk.size()<<' '<<lifts<<' '<<syndromes.size()<<' '<<ncrit<<'\n';
    }
    check(mass==420,"combined");string extra;check(!(in>>extra)&&!(proof>>extra),"trailing");
}
int main(int argc,char**argv){try{
    check(argc==4,"args");ifstream in(argv[1]),proof(argv[2]);ofstream out(argv[3]);check(in&&proof&&out,"paths");
    verify(in,proof,out);out.close();check(out.good(),"output");cout<<"LIFT 420 2940"<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
