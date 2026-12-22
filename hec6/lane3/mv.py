"""Sparsest reweighting (min L1 change, or few changes) that removes the Bell part, on own vertices. Prints the local move."""
import sys; sys.path.insert(0,'..')
import numpy as np, highspy
from bellx import build, entropies, cutmat, G7
inf=highspy.kHighsInf
def move(N,n,W,g=None,tol=1e-5,maxit=400,seed=0,frac=1.0,cost=None):
    I=cutmat(N,n); S,arg=entropies(N,n,W,I); g0=(S[1]+S[2]-S[3])/2; g=g0*frac if g is None else g
    T=np.array([S[m]-(g if (m&1)!=(m>>1&1) else 0) for m in range(1<<N)]); q=(1<<N)-1
    P=[(i,j) for i in range(n) for j in range(i+1,n)]; Pi=np.array([p[0] for p in P]); Pj=np.array([p[1] for p in P]); M=len(P); w0=W[Pi,Pj]; rg=np.random.default_rng(seed)
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
    # w=w0+u-v, u>=0, 0<=v<=w0
    for e in range(M): h.addVar(0,inf); 
    for e in range(M): h.addVar(0,float(w0[e]))
    for e in range(2*M): h.changeColCost(e,(1+.01*rg.random())*(1 if cost is None else cost(P[e%M],w0[e%M],e<M)))
    seen=set()
    def side(m,j): return np.concatenate([[m>>i&1 for i in range(N)],[0],I[j]]).astype(int)
    def row(m,j,lo,hi):
        s=side(m,j); c=np.nonzero(s[Pi]!=s[Pj])[0]; b=float(w0[c].sum()); h.addRow(lo-b if lo>-inf else -inf,hi-b if hi<inf else inf,2*len(c),np.concatenate([c,c+M]).astype(np.int32),np.concatenate([np.ones(len(c)),-np.ones(len(c))]))
    for m in range(1,q+1): row(m,arg[m],-inf,T[m]); row(m,arg[m],T[m],inf); seen.add((m,int(arg[m])))
    for it in range(maxit):
        h.run(); 
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None,g,S,(Pi,Pj,w0)
        x=np.array(h.getSolution().col_value); w=w0+x[:M]-x[M:]; V=np.zeros((n,n),np.float32); V[Pi,Pj]=w; V[Pj,Pi]=w; S2,a2=entropies(N,n,V,I); new=0
        for m in range(1,q+1):
            if S2[m]<T[m]-1e-4 and (m,int(a2[m])) not in seen: seen.add((m,int(a2[m]))); row(m,a2[m],T[m],inf); new+=1
        if not new: return w-w0,g,S,(Pi,Pj,w0)
    return None,g,S,(Pi,Pj,w0)
def fmt(d,info,lab):
    Pi,Pj,w0=info; return ' '.join(f'{lab[i]}-{lab[j]}:{w:g}{x:+.3g}' for i,j,w,x in zip(Pi,Pj,w0,d) if abs(x)>1e-4)
if __name__=='__main__':
    pair=dict(C='34',D='13',E='14',F='23',G='24',O='12')
    for drop in sys.argv[1:]:
        T=[x for x in 'CDEFGO' if x!=drop]; inner,edges=G7; edges=list(edges)+[(drop,x,1.) for x in T if set(pair[x])&set(pair[drop])]
        names='AB'+''.join(T); nodes=list(inner)+[drop]; n,W=build(6,nodes,edges,dict(zip(names,range(7)))); lab=list(names)+nodes
        d,g,S,info=move(6,n,W); print('drop',drop,'g',g,'moves:',fmt(d,info,lab) if d is not None else None,flush=True)
