"""Compute the first permitted signal span on the low-degree exceptions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exception import build,mask,rem
from links import *
def grow(G,B):
    while True:
        pool=expand(G);E=build(G);m=len(G);success=False
        reduced=[[rem(B,u&v) for u in G] for v in G];col=[0]*m
        for t in range(1,1<<(m-1)):
            k=(t&-t).bit_length()-1
            col=[x^y for x,y in zip(col,reduced[k])]
            pin={}
            for j,z in enumerate(col):
                u=1<<j
                while z:
                    b=z.bit_length()-1
                    if b not in pin:
                        pin[b]=(z,u)
                        break
                    z^=pin[b][0];u^=pin[b][1]
                if not z:
                    w=pool[t^(t>>1)]&pool[u]
                    if rem(E,w):
                        G.append(w);success=True;break
            if success:break
        if not success:return G
def sub(g,a=0,b=0):
    n=1<<len(g);x=expand(g)
    L=[mask([(i>>k)&1 for i in range(n)]) for k in range(len(g))]
    if a:L.append(expand(L)[a]&expand(L)[b])
    S=[mask([int(v.bit_count()==i) for v in x]) for i in range(1,17)]
    B=build(L+S);G=grow(L[:],B)
    return G,B
if __name__=='__main__':
    for i,h,g,ans in missed({108731,108866}):
        G,B=sub(g,3,5);print(i,len(G),len(B))
        X=expand(g);w=[v for j,v in enumerate(X) if not (3&j).bit_count()%2]
        E,D=sub([w[1<<j] for j in range(8)]);print('face',len(E),len(D))
