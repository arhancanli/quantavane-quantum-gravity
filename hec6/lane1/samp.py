"""Sample valid inequalities e with LHS in a small family L near S(G)-g b, then test e'=e-(e(b)/2)I. t terminals."""
import sys; sys.path.insert(0,'.')
exec(open('ineq.py').read().split("if __name__=='__main__':")[0])
def dualineq(P,Ls,t,T,tol=1e-7,maxit=80):
    """min z: c(L_i)<=T_i, cuts+z>=T_r. returns z,e"""
    R=region_list(t); M=len(P.E); h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
    for e in range(M): h.addVar(0,inf)
    h.addVar(0,inf); h.changeColCost(M,1.0); rows=[]
    for i,r in enumerate(Ls):
        idx=np.nonzero(P.lab[P.E[:,0],i]!=P.lab[P.E[:,1],i])[0].astype(np.int32); h.addRow(-inf,float(T[r]),len(idx),idx,np.ones(len(idx))); rows.append((r,1))
    for it in range(maxit):
        h.run(); sol=h.getSolution(); x=np.array(sol.col_value); z=x[M]; W=np.zeros((P.n,P.n)); W[P.E[:,0],P.E[:,1]]=np.maximum(x[:M],0); W=W+W.T
        v,sd=cuts(W,P.term,R); new=0
        for k,r in enumerate(R):
            if v[k]+z<T[r]-10*tol:
                idx=np.nonzero(sd[k][P.E[:,0]]!=sd[k][P.E[:,1]])[0]; h.addRow(float(T[r]),inf,len(idx)+1,np.append(idx,M).astype(np.int32),np.ones(len(idx)+1)); rows.append((r,-1)); new+=1
        if not new: break
    if new or z<1e-7: return z,None
    du=np.abs(np.array(sol.row_dual)); e={}
    for (r,s),d in zip(rows,du):
        if d>1e-8: e[r]=e.get(r,0)+s*d
    return z,e
def lset(t,m,rng):
    full=(1<<t)-1; X=[]
    while len(X)<m:
        q=int(rng.integers(1,full)); 
        if q not in X: X.append(q)
    return X
def structured(t,P,Ls,rng):
    """graph on types: inner nodes random; uses P.lab last coordinate? AB region included in Ls"""
    c=np.zeros(len(P.E)); return c
if __name__=='__main__':
    t=int(sys.argv[1]); m=int(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); lim=float(sys.argv[4]); fixed=[int(q) for q in sys.argv[5].split(',')] if len(sys.argv)>5 else None
    t0=time.time(); st=dict(fam=0,skip=0,G=0,e=0,delta=0,valid=0,VIOL=0,other=0); T_AB=((1<<(t+2))-1)&~3; full=(1<<(t+2))-1; found=[]
    exec(open('hunt2.py').read().split("if __name__=='__main__':")[0].split("exec(open('hunt.py')")[1].split('\n',1)[1]) if False else None
    while time.time()-t0<lim:
        X=fixed or lset(t,m,rng); LsX=[1|(x<<2) for x in X]; Ls=sorted(set(LsX)|{T_AB}); P=Stage(Ls,t); st['fam']+=1
        if not P.ok: st['skip']+=1; continue
        iAB=Ls.index(T_AB); inner=[i for i in range(P.n) if P.lab[i,iAB]==0]
        for _ in range(6):
            # random weights: spanning emphasis on inner edges, rungs, outer edges at terminals
            c=np.zeros(len(P.E)); den=rng.uniform(.3,1); wm=rng.integers(1,4)
            for k,(a,b) in enumerate(P.E):
                if rng.random()<den: c[k]=rng.integers(1,wm+1)
            W=np.zeros((P.n,P.n)); W[P.E[:,0],P.E[:,1]]=c; W=W+W.T; S,_=S_of(W,P.term,t); g=(S[1]+S[full&~2]-S[full&~3])/2; st['G']+=1
            if g<=1e-6: continue
            eps=rng.uniform(.01,.3)*g; dens=rng.uniform(.05,1)
            T={r:S[r]-(g if r&1 else 0)+(eps*rng.random()*(rng.random()<dens) if r not in Ls else 0) for r in S}
            # forbid use of AB as LHS: huge upper bound
            T[T_AB]=1e4 if rng.random()<.7 else T[T_AB]
            z,e=dualineq(P,Ls,t,T)
            if not e: continue
            st['e']+=1; d=sum(q for r,q in e.items() if r&1)
            if d<1e-6: continue
            st['delta']+=1; mx=max(abs(q) for q in e.values()); e={r:q/mx for r,q in e.items()}
            r=check(e,t)
            if r[0]=='valid': st['valid']+=1
            elif r[0]=='VIOLATED' and r[1]>1e-5:
                r0=check(e,t,bell=False)
                if r0[1] is not None and r0[1]<1e-6: st['VIOL']+=1; found.append((r[1],X,e)); print('*** counterexample candidate',round(float(r[1]),6),'X',X,'delta',round(d/mx,4),flush=True) if len(found)<4 else None
                else: st['other']+=1
            else: st['other']+=1
    print('RESULT t',t,'m',m,'fixed',fixed,st,round(time.time()-t0),'s',flush=True)
    import pickle; pickle.dump(found[:20],open(f'samp_t{t}_m{m}_{sys.argv[3]}.pkl','wb'))
