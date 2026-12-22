"""Decide realisability of a ray on its reduced vertex-type set.
w>=0 on type pairs; designated cuts: sum_e w_e [e crosses W_J] <= R_J; every J-cut U: w(U)+s_J >= R_J. min sum s = 0 iff realisable."""
import sys,time,json; sys.path.insert(0,'.')
from common import *
import highspy, scipy.sparse as sp
from scipy.sparse.csgraph import maximum_flow
def load(k):
    L=open(f'data/types_{k}.txt').read().split('\n'); return list(map(int,L[0].split())),[int(x) for x in L[1:] if x]
def term_types():
    return [sum(1<<m for m in range(1,64) if m>>i&1) for i in range(6)]+[0]
def reduced_edges(T):
    n=len(T); E=[]
    for i in range(n):
        for j in range(i+1,n):
            d=T[i]^T[j]
            if not any(k!=i and k!=j and ((T[i]^T[k])&(T[k]^T[j]))==0 for k in range(n)): E.append((i,j))
    return E
def solve(k,verbose=True,tol=1e-7,maxit=400):
    R,T=load(k); tt=term_types(); assert all(t in T for t in tt),'terminal type missing'
    tid=[T.index(t) for t in tt]; n=len(T); E=reduced_edges(T); m=len(E)
    J=list(range(1,64)); r=[R[IDX[j]] for j in J]
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); inf=highspy.kHighsInf
    for e in range(m): h.addVar(0,inf)
    for a in range(63): h.addVar(0,inf); h.changeColCost(m+a,1.0)
    bits=np.array([[T[v]>>j&1 for j in J] for v in range(n)],dtype=np.int8)
    Ei=np.array([e[0] for e in E]); Ej=np.array([e[1] for e in E])
    for a in range(63):
        c=np.nonzero(bits[Ei,a]!=bits[Ej,a])[0]; h.addRow(-inf,r[a],len(c),c.astype(np.int32),np.ones(len(c)))
    cuts=[]; seen=set()
    def add(a,side):
        key=(a,side.tobytes()); 
        if key in seen: return False
        seen.add(key); c=np.nonzero(side[Ei]!=side[Ej])[0]; c=np.append(c,m+a)
        h.addRow(r[a],inf,len(c),c.astype(np.int32),np.ones(len(c))); cuts.append((a,side.copy())); return True
    for a in range(63): add(a,bits[:,a].astype(bool))
    # seed: smallest and largest terminal cuts
    for a,j in enumerate(J):
        s=np.zeros(n,bool); s[[tid[i] for i in range(6) if j>>i&1]]=True; add(a,s)
        s=np.ones(n,bool); s[[tid[i] for i in range(7) if not (i<6 and j>>i&1)]]=False; add(a,s)
    SC=10**6; t0=time.time()
    for it in range(maxit):
        h.run(); obj=h.getInfo().objective_function_value; sol=h.getSolution(); x=np.array(sol.col_value); w=np.maximum(x[:m],0)
        W=np.zeros((n+2,n+2),dtype=np.int64); wi=np.rint(w*SC).astype(np.int64); W[Ei,Ej]=wi; W[Ej,Ei]=wi; BIG=10**9; new=0; worst=0
        for a,j in enumerate(J):
            C=W.copy()
            for i in range(7):
                v=tid[i]
                if i<6 and j>>i&1: C[n,v]=BIG
                else: C[v,n+1]=BIG
            f=maximum_flow(sp.csr_matrix(C.astype(np.int32)),n,n+1); val=f.flow_value/SC
            viol=r[a]-x[m+a]-val
            if viol>1e-5:
                worst=max(worst,viol); res=(C-f.flow.toarray())>0; reach=np.zeros(n+2,bool); reach[n]=True; st=[n]
                while st:
                    u=st.pop()
                    for v in np.nonzero(res[u]&~reach)[0]: reach[v]=True; st.append(v)
                new+=add(a,reach[:n])
        if verbose and (it%10==0 or not new): print(f'  ray {k} it {it} obj {obj:.6f} cuts {len(cuts)} new {new} worst {worst:.4f} t {time.time()-t0:.1f}s',flush=True)
        if not new: break
    return dict(k=k,R=R,T=T,E=E,obj=obj,w=w,dual=np.array(sol.row_dual),cuts=cuts,r=r,tid=tid,m=m)
if __name__=='__main__':
    import pickle
    for k in map(int,sys.argv[1:]):
        d=solve(k); print(f'RAY {k}: types {len(d["T"])} edges {d["m"]} optimum {d["obj"]:.6f}  ->','REALISABLE (numerically)' if d['obj']<1e-6 else 'NOT REALISABLE (numerically)',flush=True)
        pickle.dump(d,open(f'data/lp_{k}.pkl','wb'))
