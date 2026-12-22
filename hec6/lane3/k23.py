import sys; sys.path[:0]=['.','lane3']
import numpy as np, time, pickle, rt
from pats import graph
from bellx import reweight, entropies, cutmat
from colgen2 import CG
def target(N,n,W):
    I=cutmat(N,n); S,_=entropies(N,n,W,I); S=[float(round(float(x),6)) for x in S]; g=(S[1]+S[2]-S[3])/2
    return S,g,[0]+[S[m]-(g if (m&1)!=(m>>1&1) else 0) for m in range(1,1<<N)]
D=[(i,j,1) for i in range(2) for j in range(3)]
cases=[((3,3),(2,2,2),(1,1),(1,1,1)),((3,3),(2,2,2),(2,2),(1,2,2)),((2,3),(2,2,2),(2,2),(2,2,2)),((3,3),(1,2,2),(2,2),(2,2,2))]
for a,b,wu,wv in cases[:int(sys.argv[1])]:
    n,W,lab=graph(2,3,D,a,b,wu,wv,[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5); r=reweight(6,n,W); S,g,U=target(6,n,W)
    s=2 if any(abs(x-round(x))>1e-6 for x in U) else 1; U=[int(round(s*x)) for x in U]
    st,_,T=rt.best_types(U,6,4000); print(a,b,wu,wv,'g',g,'own',r['ok'],round(float(r['gap']),4),'types',st,len(T) if T else None,'S singles',[S[1<<i] for i in range(6)],'S_AB',S[3],flush=True)
    t=time.time(); c=CG(U,6); d=c.run(100,verbose=False); print('   ->',{k:v for k,v in d.items() if k!='sol'},round(time.time()-t,1),flush=True)
    if d['status']=='realisable':
        q=d['sol']; from exact39 import check; print('   exact',check(U,q)); pickle.dump((U,q),open('lane3/k23_sol.pkl','wb'))
