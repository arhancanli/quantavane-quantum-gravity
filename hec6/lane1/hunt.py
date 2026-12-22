import sys,time; sys.path.insert(0,'.')
from cegar import *
def own(S,t,W,term,tol=1e-6):
    n=len(W); P=type('P',(),{})(); full=(1<<(t+2))-1; R=list(S); g=(S[1]+S[full&~2]-S[full&~3])/2
    if g<=1e-6: return 0,0,[]
    T={r:S[r]-(g if r&1 else 0) for r in R}; E=np.array([(i,j) for i in range(n) for j in range(i+1,n)]); M=len(E)
    h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
    for e in range(M): h.addVar(0,inf)
    h.addVar(0,inf); h.changeColCost(M,1.0)
    v,sd=cuts(W,term,R)
    def add(lo,hi,side,sl):
        idx=np.nonzero(side[E[:,0]]!=side[E[:,1]])[0].astype(np.int32); co=np.ones(len(idx))
        if sl: idx=np.append(idx,M).astype(np.int32); co=np.ones(len(idx))
        h.addRow(lo,hi,len(idx),idx,co)
    for k,r in enumerate(R): add(-inf,float(T[r]),sd[k],False)
    for k,r in enumerate(R): add(float(T[r]),inf,sd[k],True)
    for it in range(60):
        h.run(); sol=h.getSolution(); x=np.array(sol.col_value); z=x[M]; V=np.zeros((n,n)); V[E[:,0],E[:,1]]=np.maximum(x[:M],0); V=V+V.T
        v,s2=cuts(V,term,R); new=0
        for k,r in enumerate(R):
            if v[k]+z<T[r]-10*tol: add(float(T[r]),inf,s2[k],True); new+=1
        if not new: break
    du=np.abs(np.array(sol.row_dual)[:len(R)]); o=np.argsort(-du); return z/g,g,[R[k] for k in o if du[k]>1e-7]
def gen(rng,t):
    nu=rng.integers(2,6); nv=rng.integers(3,7); nz=rng.integers(0,5); n=2+t+nu+nv+nz; W=np.zeros((n,n))
    U=range(2+t,2+t+nu); V=range(2+t+nu,2+t+nu+nv); Z=range(2+t+nu+nv,n); T=range(2,2+t)
    wt=lambda:float(rng.integers(1,4)) if rng.random()<.5 else 1.
    def e(a,b,w): W[a,b]+=w; W[b,a]+=w
    puv=rng.uniform(.4,1)
    for u in U:
        e(0,u,wt())
        for v in V:
            if rng.random()<puv: e(u,v,wt())
        if nz and rng.random()<.7: e(u,Z[rng.integers(nz)],wt())
        elif rng.random()<.7: e(u,T[rng.integers(t)],wt())
    for k,v in enumerate(V):
        e(1,v,wt())
        if rng.random()<.85: e(v,T[k%t],wt())
        elif nz: e(v,Z[rng.integers(nz)],wt())
    for z in Z:
        for k in rng.choice(t,rng.integers(2,5),replace=False): e(z,T[k],wt())
        if rng.random()<.2: e(z,Z[rng.integers(nz)],wt()) 
    np.fill_diagonal(W,0); return W
def mutate(W,rng,t):
    W=W.copy(); n=len(W)
    for _ in range(rng.integers(1,4)):
        i,j=rng.choice(n,2,replace=False)
        if W[i,j]>0: w=max(0,W[i,j]+rng.choice([-1,1]))
        elif min(i,j)>=2+t or rng.random()<.3: w=1.
        else: continue
        W[i,j]=W[j,i]=w
    return W
if __name__=='__main__':
    t=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); lim=float(sys.argv[3]); t0=time.time(); term=list(range(t+2)); cnt=pos=0; ownbad=0; best=0; cur=None; stag=0; tl=0; nl=0
    while time.time()-t0<lim:
        if cur is None or stag>60: W=gen(rng,t); cur=None if cur is None else None; stag=0
        else: W=mutate(cur[1],rng,t)
        S,_=S_of(W,term,t); full=(1<<(t+2))-1; g=(S[1]+S[full&~2]-S[full&~3])/2; cnt+=1
        if g<=1e-6: stag+=1; continue
        pos+=1; r,g,L=own(S,t,W,term)
        if cur is None or r>=cur[0]-1e-9:
            if cur and r<=cur[0]+1e-6: stag+=1
            else: stag=0
            cur=(r,W)
        else: stag+=1
        if r>1e-3:
            ownbad+=1
            L=[q for q in L][:7]
            if not L: continue
            nl+=1
            P=Stage(sorted(set(L)|{full&~3}),t)
            if not P.ok: tl+=1; continue
            d=decide(S,t,sorted(set(L)|{full&~3}),maxstage=1,tlimit=20)
            if d[0]=='NOT':
                if d[1]>best+1e-5: best=d[1]; print('*** NOT realisable: gap/g',round(float(best),5),'own',round(r,4),'g',g,'L',d[2],flush=True); np.save(f'NOT_t{t}_{sys.argv[2]}.npy',W)
    print('RESULT t',t,'seed',sys.argv[2],'graphs',cnt,'I>0',pos,'own-bad',ownbad,'stage tests',nl,'skipped',tl,'best NOT gap',best,round(time.time()-t0),'s',flush=True)
