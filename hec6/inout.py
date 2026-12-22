"""Realisability by in-out cutting planes. min sum_J max(0, w(W_J)-S_J) s.t. every J-cut >= S_J.
lo = LP bound (valid lower bound), up = value at a cut-feasible point. up~0: realisable. lo>0: not realisable."""
import sys,time,pickle; import numpy as np, highspy, scipy.sparse as sp; from scipy.sparse.csgraph import maximum_flow; import rt
def inout(S,N,T,tlimit=60,alpha=0.35,tol=1e-3,verbose=False,extra_w=None):
    F=(1<<N)-1; q=F; J=list(range(1,F+1)); n=len(T); tt=[sum(1<<m for m in J if m>>i&1) for i in range(N)]+[0]; tid=[T.index(t) for t in tt]
    E=rt.reduced_edges(T); m=len(E); Ei=np.array([e[0] for e in E]); Ej=np.array([e[1] for e in E]); r=np.array([S[j] for j in J],float)
    bits=np.array([[t>>j&1 for j in J] for t in T],dtype=bool); D=(bits[Ei]!=bits[Ej]).T.astype(float)
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); inf=highspy.kHighsInf
    for e in range(m): h.addVar(0,inf)
    for a in range(q): h.addVar(0,inf); h.changeColCost(m+a,1.0)
    for a in range(q): c=np.nonzero(D[a])[0]; h.addRow(-inf,r[a],len(c)+1,np.append(c,m+a).astype(np.int32),np.append(np.ones(len(c)),-1.0))
    seen=set(); cuts=[]
    def add(a,s):
        k=(a,s.tobytes())
        if k in seen: return 0
        seen.add(k); c=np.nonzero(s[Ei]!=s[Ej])[0].astype(np.int32); h.addRow(r[a],inf,len(c),c,np.ones(len(c))); cuts.append((a,s.copy())); return 1
    src=[[tid[i] for i in range(N) if j>>i&1] for j in J]; snk=[[tid[i] for i in range(N+1) if not(i<N and j>>i&1)] for j in J]
    for a in range(q):
        add(a,bits[:,a]); s=np.zeros(n,bool); s[src[a]]=True; add(a,s); s=np.ones(n,bool); s[snk[a]]=False; add(a,s)
    SC=2*10**5; BIG=2*10**8; val=lambda w: float(np.maximum(D@w-r,0).sum())
    def separate(w):
        W=np.zeros((n+2,n+2),dtype=np.int64); wi=np.rint(w*SC).astype(np.int64); W[Ei,Ej]=wi; W[Ej,Ei]=wi; new=0; viol=0; ratio=1.0
        for a in range(q):
            C=W.copy(); C[n,src[a]]=BIG; C[snk[a],n+1]=BIG; f=maximum_flow(sp.csr_matrix(C.astype(np.int32)),n,n+1); v=f.flow_value/SC; ratio=min(ratio,v/r[a]) if r[a] else ratio
            if v<r[a]-2e-5:
                viol+=1; rs=(C-f.flow.toarray())>0
                for s0,mat in((n,rs),(n+1,rs.T)):
                    re=np.zeros(n+2,bool); re[s0]=True; fr=re.copy()
                    while fr.any(): fr=mat[fr].any(0)&~re; re|=fr
                    new+=add(a,re[:n] if s0==n else ~re[:n])
        return viol,new,ratio
    win=np.full(m,float(r.max())); up=val(win); lo=0; t0=time.time(); st='timeout'; it=0
    while time.time()-t0<tlimit:
        it+=1; h.run(); lo=h.getInfo().objective_function_value; wo=np.maximum(np.array(h.getSolution().col_value)[:m],0)
        if lo>tol: st='not'; break
        al=alpha
        for _ in range(12):
            w=al*win+(1-al)*wo; viol,new,ratio=separate(w)
            if ratio>0.5:                             # scaling a point up repairs its cuts: always a usable upper bound
                wf=w/min(ratio,1.0); u=val(wf)
                if u<up: up,win=u,wf
            if viol: break
            al/=2.5
        if verbose and it%10==1: print(f'   it {it} lo {lo:.5f} up {up:.5f} cuts {len(cuts)} viol {viol} ratio {ratio:.4f} t {time.time()-t0:.1f}',flush=True)
        if up<tol: st='realisable'; break
        if not viol: st='realisable'; win=wo; up=val(wo); break
    return dict(status=st,lo=lo,up=up,it=it,types=n,edges=m,sec=time.time()-t0,E=E,w=win,T=T,S=S,N=N,tid=tid,cuts=cuts,dual=np.array(h.getSolution().row_dual))
if __name__=='__main__':
    from common import RAYS,IDX
    k=sys.argv[1]
    if k=='ghz': S=[0]+[int((m&7)!=0) for m in range(1,64)]
    elif k.isdigit(): S=[0]+[RAYS[int(k)][IDX[m]] for m in range(1,64)]
    else: S=pickle.load(open(f'data/cand_{k}.pkl','rb'))[3]
    st,W,Ty=rt.best_types(S,6,20000); d=inout(W,6,Ty,tlimit=float(sys.argv[2]),verbose=len(sys.argv)>3); print(k,{x:(round(d[x],5) if isinstance(d[x],float) else d[x]) for x in('status','lo','up','it','types','sec')},flush=True); pickle.dump(d,open(f'data/io_{k}.pkl','wb'))
