#include "../r06_pi/maketree.hpp"
int main(int argc,char**argv){
    assert(argc==4);init();ifstream src(argv[1]);ofstream tape(argv[2],ios::binary),out(argv[3]);
    Avoid none;int n;src>>n;long nodes=0,cells=0,bytes=0;assert(n>0&&n<=64);
    for(int j=0;j<n;j++){
        int id,g[8];Cube x;x.n=256;x.d=8;src>>id>>x.x[0];for(int&t:g)src>>t;assert(src);
        for(int i=1;i<256;i++)x.x[i]=x.x[i&(i-1)]^g[bit(i)];
        assert(x.need()&&!x.hot().a);out<<id;
        for(int p=1;p<256;p++){
            int tag=0;
            for(int b=0;b<2;b++){
                Cube y;y.cut(x,p,b);Attempt t(none,50000);
                if(t.test(y,2)){
                    tag=1+b;tape.put(tag);tape.write((const char*)t.tape.data(),t.tape.size());
                    nodes+=t.tally.nodes;cells+=t.tally.cells;bytes+=t.tape.size();break;
                }
            }
            if(!tag)tape.put(0);
            bytes++;out<<' '<<tag;
        }
        out<<'\n';
    }
    string extra;assert(!(src>>extra));out.close();tape.close();assert(tape&&out);
    cout<<"TREES "<<nodes<<' '<<cells<<' '<<bytes<<endl;
}
