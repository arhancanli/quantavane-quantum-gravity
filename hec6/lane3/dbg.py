import sys; sys.path[:0]=['.','lane3']
import numpy as np, highspy, itertools
from scipy.optimize import linprog
from pats import graph
from bellx import entropies, cutmat, reweight
D=[(i,j,1) for i in range(2) for j in range(3)]
def own(N,n,W,g=None,maxit=60):
    """scipy/HiGHS cutting planes, exact equality wanted; returns (feasible?, w, slack)"""
    I=cutmat(N,n); S,arg=entropies(N,n,W,I); g=(S[1]+S[2]-S[3])/2 if g is None else g; q=(1<<N)-1
    T=np.array([S[m]-(g if (m&1)!=(m>>1&1) else 0) for m in range(1<<N)],float); P=np.array([(i,j) for i in range(n) for j in range(i+1,n)]); M=len(P)
    side=lambda m,j: np.concatenate([[m>>i&1 for i in range(N)],[0],I[j]]).astype(int)
    row=lambda m,j: (side(m,j)[P[:,0]]!=side(m,j)[P[:,1]]).astype(float)
    U=np.array([row(m,arg[m]) for m in range(1,q+1)]); cuts={(m,int(arg[m])) for m in range(1,q+1)}
    for it in range(maxit):
        L=sorted(cuts); A=np.vstack([np.hstack([U,np.zeros((q,1))]),np.hstack([-np.array([row(m,j) for m,j in L]),-np.ones((len(L),1))])]); b=np.concatenate([T[1:],-np.array([T[m] for m,_ in L])])
        r=linprog(np.append(np.zeros(M),1.0),A_ub=A,b_ub=b,bounds=(0,None),method='highs'); 
        if r.x is None: return 'LPfail',r.message,None
        w=r.x[:M]; t=r.x[M]
        if t>1e-6: return False,w,t
        V=np.zeros((n,n),np.float32); V[P[:,0],P[:,1]]=w; V[P[:,1],P[:,0]]=w; S2,a2=entropies(N,n,V,I); new={(m,int(a2[m])) for m in range(1,q+1) if S2[m]<T[m]-1e-4}-cuts
        if not new: return bool((S2[1:]>T[1:]-1e-3).all()),w,t
        cuts|=new
    return None,None,None
if __name__=='__main__':
    for a,b,wu,wv in [((2,2),(1,1,1),(1,1),(1,1,1)),((3,3),(2,2,2),(1,1),(1,1,1)),((3,3),(2,2,2),(2,2),(1,2,2)),((2,3),(2,2,2),(2,2),(2,2,2)),((3,3),(1,2,2),(2,2),(2,2,2))]:
        n,W,lab=graph(2,3,D,a,b,wu,wv,[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5); r=own(6,n,W); q=reweight(6,n,W); print(a,b,wu,wv,'own LP:',r[0],'slack',r[2],'| bellx.reweight',q['ok'],q['gap'],q['it'],flush=True)
