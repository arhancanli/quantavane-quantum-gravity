"""Exact-by-LP realisability of an entropy vector S (dict/list indexed by mask 1..2^N-1, purifier not in any mask)."""
import subprocess,time,itertools
import numpy as np, highspy, scipy.sparse as sp
from scipy.sparse.csgraph import maximum_flow
HERE=__import__('os').environ['QG_ROOT']+'/hec6/'
def bell(N,i,j): return [0]+[int((m>>i&1)!=(m>>j&1 if j<N else 0)) for m in range(1,1<<N)]
def swap_purifier(S,N,o):               # rename so that party o becomes the purifier
    F=(1<<N)-1; T=[0]*(F+1)
    for m in range(1,F+1): T[m]=S[(F&~m)|(1<<o)] if m>>o&1 else S[m]
    return T                            # new set m containing o (old purifier) = complement of old set
def ival(x):
    if int(x)!=x: raise ValueError('entropies must be integers')
    return int(x)
def types(S,N,limit=3000):
    r=subprocess.run([HERE+'ntypes',str(N),str(limit)],input=' '.join(str(ival(x)) for x in S[1:]),capture_output=True,text=True)
    if r.returncode==2: return 'SSA',None
    if r.returncode==3: return 'BIG',None
    if r.returncode!=0: raise RuntimeError(f'ntypes failed (code {r.returncode}): no verdict')     # referee 22 Dec: a killed lister must never look like an empty list
    T=[int(x,16) for x in r.stdout.split()]; tt=[sum(1<<m for m in range(1,1<<N) if m>>i&1) for i in range(N)]+[0]
    if not set(tt)<=set(T): raise RuntimeError('label list lacks a party: no verdict')
    return 'ok',T
def best_types(S,N,limit=3000):
    best=None; big=False
    for o in range(N+1):
        W=S if o==N else swap_purifier(S,N,o); st,T=types(W,N,limit)
        if st=='SSA': return 'SSA',None,None
        if st=='BIG': big=True; continue
        if best is None or len(T)<len(best[1]): best=(W,T)
    return ('BIG',None,None) if best is None else ('ok',*best)
def reduced_edges(T):
    n=len(T); E=[]
    for i in range(n):
        for j in range(i+1,n):
            if not any(k!=i and k!=j and not ((T[i]^T[k])&(T[k]^T[j])) for k in range(n)): E.append((i,j))
    return E
def lp(S,N,T,maxit=600,tlimit=60,stop_infeasible=1e-4):
    """returns dict(status realisable|not|timeout). Not realisable as soon as the relaxation optimum is >0 (more cuts only raise it)."""
    F=(1<<N)-1; J=list(range(1,F+1)); q=F; n=len(T)
    tt=[sum(1<<m for m in J if m>>i&1) for i in range(N)]+[0]; tid=[T.index(t) for t in tt]
    E=reduced_edges(T); m=len(E); Ei=np.array([e[0] for e in E]); Ej=np.array([e[1] for e in E]); r=np.array([S[j] for j in J],float)
    bits=np.array([[t>>j&1 for j in J] for t in T],dtype=bool); h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); inf=highspy.kHighsInf
    for e in range(m): h.addVar(0,inf)
    for a in range(q): h.addVar(0,inf); h.changeColCost(m+a,1.0)
    for a in range(q):
        c=np.nonzero(bits[Ei,a]!=bits[Ej,a])[0].astype(np.int32); h.addRow(-inf,r[a],len(c),c,np.ones(len(c)))
    seen=set(); cuts=[]
    def add(a,side):
        k=(a,side.tobytes())
        if k in seen: return 0
        seen.add(k); c=np.append(np.nonzero(side[Ei]!=side[Ej])[0],m+a).astype(np.int32); h.addRow(r[a],inf,len(c),c,np.ones(len(c))); cuts.append((a,side.copy())); return 1
    for a,j in enumerate(J):
        add(a,bits[:,a]); s=np.zeros(n,bool); s[[tid[i] for i in range(N) if j>>i&1]]=True; add(a,s)
        s=np.ones(n,bool); s[[tid[i] for i in range(N+1) if not(i<N and j>>i&1)]]=False; add(a,s)
    SC=2*10**5; BIG=10**8; t0=time.time(); res='timeout'
    for it in range(maxit):
        h.run(); obj=h.getInfo().objective_function_value; sol=h.getSolution(); x=np.array(sol.col_value); w=np.maximum(x[:m],0)
        if obj>stop_infeasible: res='not'; break
        W=np.zeros((n+2,n+2),dtype=np.int64); wi=np.rint(w*SC).astype(np.int64); W[Ei,Ej]=wi; W[Ej,Ei]=wi; new=0
        for a,j in enumerate(J):
            C=W.copy()
            for i in range(N+1):
                if i<N and j>>i&1: C[n,tid[i]]=BIG
                else: C[tid[i],n+1]=BIG
            f=maximum_flow(sp.csr_matrix(C.astype(np.int32)),n,n+1)
            if r[a]-x[m+a]-f.flow_value/SC>1e-4:
                rs=(C-f.flow.toarray())>0
                for src,mat in ((n,rs),(n+1,rs.T)):
                    reach=np.zeros(n+2,bool); reach[src]=True; fr=reach.copy()
                    while fr.any(): fr=mat[fr].any(0)&~reach; reach|=fr
                    new+=add(a,reach[:n] if src==n else ~reach[:n])
        if not new: res='realisable'; break
        if time.time()-t0>tlimit: break
    return dict(status=res,obj=obj,it=it+1,types=n,edges=m,E=E,w=w,T=T,S=S,N=N,tid=tid,cuts=cuts,dual=np.array(sol.row_dual),sec=time.time()-t0)
def decide(S,N,limit=3000,**k):
    st,W,T=best_types(S,N,limit)
    if st!='ok': return dict(status=st)
    return lp(W,N,T,**k)
