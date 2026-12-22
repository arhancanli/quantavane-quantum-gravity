"""Compact exact form: one flow per region instead of lazily added cuts. Feasible iff realisable on type set T. Interior point, so one solve."""
import sys,time,pickle; import numpy as np, highspy, scipy.sparse as sp; import rt
def flow_lp(S,N,T,tlimit=100,threads=2):
    F=(1<<N)-1; J=list(range(1,F+1)); n=len(T); tt=[sum(1<<m for m in J if m>>i&1) for i in range(N)]+[0]; tid=[T.index(t) for t in tt]
    E=rt.reduced_edges(T); m=len(E); Ei=np.array([e[0] for e in E]); Ej=np.array([e[1] for e in E]); q=F; bits=np.array([[t>>j&1 for j in J] for t in T],dtype=bool)
    nonterm=[v for v in range(n) if v not in tid]; row_of=-np.ones(n,int); row_of[nonterm]=range(len(nonterm))
    # variables: w (m), per region a: p,g >=0 with flow=p-g on edge i->j; slack s_a
    nv=m+q*(2*m)+q; R=[];C=[];V=[];lo=[];hi=[];r=0
    def add(rows,cols,vals): R.append(rows);C.append(cols);V.append(vals)
    for a in range(q):                              # designated cut <= S
        c=np.nonzero(bits[Ei,a]!=bits[Ej,a])[0]; add(np.full(len(c),r),c,np.ones(len(c))); lo.append(-np.inf);hi.append(S[J[a]]); r+=1
    for a in range(q):
        P=m+a*2*m; G=P+m
        add(np.r_[np.arange(m),np.arange(m),np.arange(m)]+r,np.r_[P+np.arange(m),G+np.arange(m),np.arange(m)],np.r_[np.ones(2*m),-np.ones(m)]); lo+= [-np.inf]*m; hi+=[0]*m; r+=m   # p+g<=w
        for side,s1,s2 in((Ei,1,-1),(Ej,-1,1)):
            k=np.nonzero(row_of[side]>=0)[0]; add(r+row_of[side[k]],P+k,np.full(len(k),float(s1))); add(r+row_of[side[k]],G+k,np.full(len(k),float(s2)))
        lo+=[0]*len(nonterm); hi+=[0]*len(nonterm); r+=len(nonterm)
        src=np.zeros(n,bool); src[[tid[i] for i in range(N) if J[a]>>i&1]]=True
        for side,s1 in((Ei,1),(Ej,-1)):
            k=np.nonzero(src[side])[0]; add(np.full(len(k),r),P+k,np.full(len(k),float(s1))); add(np.full(len(k),r),G+k,np.full(len(k),float(-s1)))
        add(np.array([r]),np.array([nv-q+a]),np.array([1.])); lo.append(S[J[a]]);hi.append(np.inf); r+=1
    A=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(r,nv)); A.sum_duplicates()
    lp=highspy.HighsLp(); lp.num_col_=nv; lp.num_row_=r; c=np.zeros(nv); c[nv-q:]=1; lp.col_cost_=c; lp.col_lower_=np.zeros(nv); lp.col_upper_=np.full(nv,highspy.kHighsInf)
    lp.row_lower_=np.where(np.isinf(lo),-highspy.kHighsInf,lo); lp.row_upper_=np.where(np.isinf(hi),highspy.kHighsInf,hi)
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise; lp.a_matrix_.start_=A.indptr; lp.a_matrix_.index_=A.indices; lp.a_matrix_.value_=A.data
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('solver','ipm'); h.setOptionValue('run_crossover','off'); h.setOptionValue('threads',threads); h.setOptionValue('time_limit',float(tlimit)); h.passModel(lp); t=time.time(); h.run()
    x=np.array(h.getSolution().col_value); return dict(status=str(h.getModelStatus()),obj=h.getInfo().objective_function_value,sec=time.time()-t,shape=(r,nv),types=n,edges=m,w=x[:m] if len(x) else None,E=E,T=T,S=S,N=N,tid=tid)
if __name__=='__main__':
    from common import RAYS,IDX
    if sys.argv[1]=='ray': S=[0]+[RAYS[int(sys.argv[2])][IDX[m]] for m in range(1,64)]
    elif sys.argv[1]=='ghz': S=[0]+[int((m&7)!=0) for m in range(1,64)]
    else: S=pickle.load(open(f'data/cand_{sys.argv[2]}.pkl','rb'))[3]
    st,W,Ty=rt.best_types(S,6,20000); d=flow_lp(W,6,Ty); print(sys.argv[1:],{k:d[k] for k in('status','obj','sec','shape','types','edges')},flush=True)
    pickle.dump(d,open(f'data/flow_{sys.argv[1]}_{sys.argv[2]}.pkl','wb'))
