#include "space.hpp"
struct View{
    Space start;Span B,W;T points;unordered_map<T,bool,Hash> live;
    void make(int p,const int *word){
        T colors[17],linear[7];
        for(int t=1;t<128;t++)if(!__builtin_parity(t&p)){
            points.set(t);colors[__builtin_popcount(word[t])].set(t);
            for(int x=t;x;x&=x-1)linear[bit(x)].set(t);
        }
        for(T w:linear){if(!B.add(w))continue;start.append(w);}
        for(T z:colors){B.add(z);W.add(z);}assert(start.s.size==7-(p!=0));
    }
    bool possible(T g,Budget &limit){
        T key=B.rem(g&points);auto it=live.find(key);
        if(it!=live.end())return it->second;
        Span D=B;D.add(key);Space e=start;weights=W;
        bool result=e.reaches(D,limit);live.emplace(key,result);return result;
    }
};
