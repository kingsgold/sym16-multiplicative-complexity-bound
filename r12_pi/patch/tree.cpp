// Decode the seven-dimensional certificates independently of the pair test.
#include "../r06_pi/readtree.hpp"
int main(int argc,char**argv){try{
    check(argc==4,"args");ifstream src(argv[1]),tape(argv[2],ios::binary);ofstream out(argv[3]);check(src&&tape&&out,"paths");
    controls();Exceptions empty;Permission allow(empty);long nodes=0,cells=0,bytes=0;
    int n;check(bool(src>>n)&&n>=1&&n<=64,"population");set<int> ids;
    for(int k=0;k<n;k++){
        int id,c;check(bool(src>>id>>c)&&id>0&&ids.insert(id).second&&c>=0&&c<65536,"key");
        V g(8);for(int&v:g)check(bool(src>>v)&&0<v&&v<65536,"input");
        V x=expand(g);check(count(x.begin(),x.end(),0)==1,"rank");for(int&t:x)t^=c;
        check(demand(x)&&!productive(x,8),"hot");out<<id;
        for(int p=1;p<256;p++){
            int code=tape.get();check(code>=0&&code<=2,"side");out<<' '<<code;bytes++;
            if(code){
                CheckTree tree{tape,allow};tree.parse(face(x,p+(code-1)*256),2);
                check(!tree.refs&&!tree.forks,"reference");nodes+=tree.nodes;cells+=tree.cells;bytes+=tree.bytes;
            }
        }
        out<<'\n';
    }
    string extra;check(!(src>>extra)&&tape.peek()==EOF,"trailing");out.close();check(out.good(),"output");
    cout<<"TREES "<<nodes<<' '<<cells<<' '<<bytes<<endl;
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<endl;return 1;}}
