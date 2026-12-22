"""JC graph with terminal X turned into an inner vertex joined to some others (t=5). Extract the Bell part with new vertices and print a sparse graph."""
import sys; sys.path.insert(0,'..')
import numpy as np, itertools, time, pickle
from bellx import build, entropies, cutmat, G7, reweight
from colgen2 import CG
import highspy
def show(sol,N,names,tol=1e-6):
    E,T,w,tid,S=sol['E'],sol['T'],sol['w'],sol['tid'],sol['S']; nm={t:names[i] for i,t in enumerate(tid)}; q=(1<<N)-1
    # sparsify: random-objective LP over support with cuts
    out=[]
    for (i,j),x in zip(E,w):
        if x>tol: out.append((nm.get(i,f'n{i}'),nm.get(j,f'n{j}'),round(float(x),3)))
    return out
if __name__=='__main__':
    drop=sys.argv[1]; wt=float(sys.argv[2]) if len(sys.argv)>2 else 1.0
    pair=dict(C='34',D='13',E='14',F='23',G='24',O='12'); T=[x for x in 'CDEFGO' if x!=drop]
    inner,edges=G7; edges=list(edges)+[(drop,x,wt) for x in T if set(pair[x])&set(pair[drop])]
    names='AB'+''.join(T); n,W=build(6,list(inner)+[drop],edges,dict(zip(names,range(7))))
    I=cutmat(6,n); S,arg=entropies(6,n,W,I); g=(S[1]+S[2]-S[3])/2; print('drop',drop,'wt',wt,'n',n,'S_A,S_B,S_AB',S[1],S[2],S[3],'g',g,flush=True)
    r=reweight(6,n,W); print('own vertices ok:',r['ok'],'gap',r['gap'],flush=True)
    U=[0]+[float(S[m]-(g if (m&1)!=(m>>1&1) else 0)) for m in range(1,64)]
    c=CG(U,6); t=time.time(); d=c.run(120); print(d['status'],'used',d.get('used'),'types',d.get('types'),'rounds',d.get('rounds'),round(time.time()-t,1),'s',flush=True)
    pickle.dump(dict(U=U,S=S,names=names,W=W,sol=d.get('sol')),open(f'jc5_{drop}_{wt}.pkl','wb'))
    if d['status']=='realisable':
        for e in show(d['sol'],6,names): print(e,end=' ')
        print()
