"""Bipartite patterns D between u's (near A) and v's (near B); every boundary vertex hangs on a terminal given by a map. Own-vertex Bell removal test."""
import sys; sys.path.insert(0,'..')
import numpy as np, itertools, time
from bellx import build, reweight, entropies, cutmat
from mv import move, fmt
def graph(nu,nv,D,a,b,wu,wv,tu,tv,t):
    """D list of (i,j,c). tu[i], tv[j] dict terminal->weight"""
    names={'A':0,'B':1}; names.update({f't{k}':k+2 for k in range(t)}); inner=[f'u{i}' for i in range(nu)]+[f'v{j}' for j in range(nv)]
    E=[('A',f'u{i}',a[i]) for i in range(nu)]+[(f'v{j}','B',b[j]) for j in range(nv)]+[(f'u{i}',f'v{j}',c) for i,j,c in D]
    E+=[(f'u{i}',f't{k}',wu[i]*x) for i in range(nu) for k,x in tu[i].items()]+[(f'v{j}',f't{k}',wv[j]*x) for j in range(nv) for k,x in tv[j].items()]
    n,W=build(t+1,inner,E,names); return n,W,['A','B']+[f't{k}' for k in range(t)]+inner
if __name__=='__main__':
    D=[(i,j,1) for i in range(2) for j in range(3)]; t=5; cnt=0; bad=0; t0=time.time(); hist={}
    for a1,a2,w1,w2 in itertools.product((1,2,3),(1,2,3),(0,1,2),(0,1,2)):
        for bv in itertools.combinations_with_replacement((0,1,2),3):
            for wv in itertools.product((1,2),repeat=3):
                n,W,lab=graph(2,3,D,(a1,a2),bv,(w1,w2),wv,[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5)
                r=reweight(6,n,W)
                if r is None: continue
                cnt+=1; hist[r['ok']]=hist.get(r['ok'],0)+1
                if not r['ok'] and bad<5: bad+=1; print('FAIL own',a1,a2,w1,w2,bv,wv,'g',r['gamma'],'gap',r['gap'],flush=True)
        if time.time()-t0>150: break
    print('K23 tests with g>0:',cnt,hist,round(time.time()-t0,1),'s')
    n,W,lab=graph(2,3,D,(2,2),(1,1,1),(1,1),(1,1,1),[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5); d,g,S,info=move(6,n,W); print('unit K23 g',g,'move',fmt(d,info,lab) if d is not None else None)
