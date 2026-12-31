#include "../r05_pi/cube.cpp"
#include "../r06_pi/support.hpp"
using Bin=array<short,17>;using Shape=array<Bin,17>;
struct Table{
    int n,c[17]{},rows[9]{};Bin walsh[512]{};
    Table(int d,istream&in):n(1<<d){
        for(int j=0;j<d;j++){
            int a;in>>a;rows[j]=a;assert(in&&a>0&&a<65536);
            for(int k=0;k<16;k++)if(a>>k&1)c[k]|=1<<j;
        }
        for(int i=0;i<n;i++){
            int w=0;for(int k=0;k<16;k++)w+=__builtin_parity(i&c[k]);
            walsh[i][w]=1;
        }
        for(int s=1;s<n;s*=2)for(int i=0;i<n;i++)if(i&s)for(int w=0;w<=16;w++){
            int a=walsh[i^s][w],b=walsh[i][w];walsh[i^s][w]=a+b;walsh[i][w]=a-b;
        }
    }
    Shape key(int p)const{
        Shape k{};
        for(int i=0;i<17;i++)for(int w=0;w<=16;w++)k[i][w]=walsh[c[i]][w]+(p?walsh[p^c[i]][w]:walsh[c[i]][w]);
        sort(k.begin(),k.begin()+16);return k;
    }
};

int main(int argc,char**argv){
    assert(argc==3);ifstream in(argv[1]);ofstream file(argv[2]);assert(in&&file);init();
    set<Shape> weak,open;int m;in>>m;assert(m==92);
    while(m--){int id,h,q;in>>id>>h>>q;Table t(8,in);weak.insert(t.key(0));if(!q)open.insert(t.key(0));}
    int n,won=0;in>>n;assert(n==155);
    for(int j=0;j<n;j++){
        int id,h;in>>id>>h;Table t(9,in);Flag status{};bool can=!h;
        int k;in>>k;int extra[256]={};while(k--){
            int p,q,v;in>>p>>q>>v;assert(p>0&&q>0&&q<256);extra[q]=v;for(int r=0;r<9;r++){int skip;in>>skip;}
        }
        for(int p=1;p<256;p++){
            Shape k=t.key(p);status[p]=!weak.count(k)?1:!open.count(k)?2:3;if(extra[p])status[p]=min(int(status[p]),extra[p]);can&=status[p]!=3;
        }
        if(can){Cube z;z.root(9,t.rows);can=covered(z,status);}
        file<<id<<' '<<can;for(int p=1;p<256;p++)file<<' '<<int(status[p]);file<<'\n';won+=can;
    }
    string extra;assert(!(in>>extra));file.close();assert(file);cout<<"LIFTED "<<n<<' '<<won<<endl;
}
