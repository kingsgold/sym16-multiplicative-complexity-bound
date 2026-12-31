#include "../r06_pi/maketree.hpp"
int main(int argc,char **argv){
    assert(argc==4);init();ifstream in(argv[1]);ofstream cert(argv[2],ios::binary),log(argv[3]);assert(in&&cert&&log);
    Avoid no_refs;U work=0,bytes=0;int wins=0;
    int n;in>>n;assert(0<n&&n<=2000);
    for(int j=1;j<=n;j++){
        int key,id,p,q,s,off,g[8];in>>key>>id>>p>>q>>s>>off;assert(key==j);
        for(int &x:g)in>>x;
        assert(in);Cube z;z.d=8;z.n=256;z.x[0]=off;
        for(int i=1;i<256;i++)z.x[i]=z.x[i&(i-1)]^g[bit(i)];
        Attempt a(no_refs,220000);bool ok=a.test(z,3);
        cert.put(ok);if(ok){cert.write((const char*)a.tape.data(),a.tape.size());wins++;}
        log<<key<<' '<<ok<<' '<<a.tape.size()<<' '<<a.tally.nodes<<' '<<a.tally.cells<<' '<<a.used<<' '<<a.queries<<' '<<a.trials<<' '<<(!ok&&a.limited)<<'\n';
        bytes+=1+a.tape.size();work+=a.used;
        if(j%40==0){cout<<"ROW "<<j<<' '<<wins<<' '<<work<<endl;log.flush();cert.flush();}
    }
    string end;assert(!(in>>end));cert.close();log.close();assert(cert&&log);
    cout<<"SOLVED "<<wins<<' '<<bytes<<' '<<work<<endl;
}
