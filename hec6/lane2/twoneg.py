"""Interval form of N separated negative regions, all boundary labels fixed (strongest version), m positive regions.
Data (H): p_k(x) in [0,b_k], n(x)>=0 on the m-cube, p(0)=0, n(0)=n(1)=0, p_k(1)=b_k, sum_k|dp_k|+|dn| <= z_i along direction i.
Wanted (C): psi_k monotone, sum psi_k grows by <= z_i, psi(0)=0, psi_k(1)=b_k, added part <= a/2, removed part <= a'/2,
a = z(x)-sum p - n, a' = z(xbar) - sum(b-p) - n.  Gap = least uniform slack.  Alternate: data -> dual of (C) -> data maximising it."""
import sys,time,itertools; import numpy as np, highspy, scipy.sparse as sp; inf=highspy.kHighsInf
class Pr:
    def __init__(s,m,N):
        s.m,s.N=m,N; s.V=1<<m; s.E=[(x,x|1<<i,i) for x in range(s.V) for i in range(m) if not x>>i&1]; V=s.V
        # data vector d = (z_1..m, p_k(x), n(x), aux)
        s.nz=m; s.ip=lambda k,x:m+k*V+x; s.inn=lambda x:m+N*V+x; s.nd=m+(N+1)*V; s.na=len(s.E)*(N+1)
        # (C): rows  A psi <= B d + slack ; build lists
        R=[];B=[]; ps=lambda k,x:k*V+x
        def row(a,b): R.append(a);B.append(b)
        z=lambda x:{i:1.0 for i in range(m) if x>>i&1}
        for x,y,i in s.E:
            for k in range(N): row({ps(k,x):1.,ps(k,y):-1.},{})
            r={}; 
            for k in range(N): r[ps(k,y)]=1.; r[ps(k,x)]=-1.
            row(r,{i:1.0})
        J=[c for r in range(1,N+1) for c in itertools.combinations(range(N),r)]; full=V-1
        for x in range(V):
            for c in J:
                b={s.ip(k,x):1.0 for k in c}
                if x not in(0,full):
                    for i,v in z(x).items(): b[i]=b.get(i,0)+.5
                    for k in range(N): b[s.ip(k,x)]=b.get(s.ip(k,x),0)-.5
                    b[s.inn(x)]=-.5
                row({ps(k,x):1. for k in c},b)
                b={s.ip(k,x):-1.0 for k in c}
                if x not in(0,full):
                    for i in z(full^x): b[i]=b.get(i,0)+.5
                    for k in range(N): b[s.ip(k,full)]=b.get(s.ip(k,full),0)-.5; b[s.ip(k,x)]=b.get(s.ip(k,x),0)+.5
                    b[s.inn(x)]=-.5
                row({ps(k,x):-1. for k in c},b)
        mk=lambda L,n:sp.csr_matrix(([v for r in L for v in r.values()],([i for i,r in enumerate(L) for _ in r],[j for r in L for j in r])),shape=(len(L),n))
        s.A=mk(R,N*V); s.B=mk(B,s.nd); s.nr=len(R)
        h=s.new(); 
        for j in range(N*V): h.addVar(-inf,inf)
        h.addVar(0,inf); h.changeColCost(N*V,1.0); s.addm(h,sp.hstack([s.A,-np.ones((s.nr,1))]).tocsr(),np.full(s.nr,-inf),np.zeros(s.nr)); s.hC=h
        # (H)
        h=s.new(); nv=s.nd+s.na
        for j in range(nv): h.addVar(0,inf)
        for k in range(N): h.changeColBounds(s.ip(k,0),0,0)
        h.changeColBounds(s.inn(0),0,0); h.changeColBounds(s.inn(full),0,0); L=[];up=[]
        for q,(x,y,i) in enumerate(s.E):
            t={i:-1.0}
            for k in range(N+1):
                v=s.nd+q*(N+1)+k; a,b=(s.ip(k,x),s.ip(k,y)) if k<N else (s.inn(x),s.inn(y)); L.append({b:1.,a:-1.,v:-1.}); L.append({a:1.,b:-1.,v:-1.}); t[v]=1.0
            L.append(t)
        for k in range(N):
            for x in range(1,full): L.append({s.ip(k,x):1.0,s.ip(k,full):-1.0})
        up=[0.0]*len(L); L.append({i:1.0 for i in range(m)}); s.addm(h,mk(L,nv),np.append(np.full(len(L)-1,-inf),1.0),np.append(up,1.0)); s.hH=h; s.nv=nv
    def new(s): h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); return h
    def addm(s,h,A,lo,up): h.addRows(A.shape[0],lo.astype(float),up.astype(float),A.nnz,A.indptr[:-1].astype(np.int32),A.indices.astype(np.int32),A.data.astype(float))
    def data(s,cost): 
        s.hH.changeColsCost(s.nv,np.arange(s.nv,dtype=np.int32),np.append(-cost,np.zeros(s.na))); s.hH.run(); x=np.array(s.hH.getSolution().col_value); return x[:s.nd]
    def gap(s,d):
        s.hC.changeRowsBounds(s.nr,np.arange(s.nr,dtype=np.int32),np.full(s.nr,-inf),s.B@d); s.hC.run(); return s.hC.getInfo().objective_function_value,np.minimum(np.array(s.hC.getSolution().row_dual),0)
    def climb(s,rng,rounds=12):
        d=s.data(rng.normal(size=s.nd)*(rng.random(s.nd)<rng.choice([.1,.3,1]))); best=0
        for _ in range(rounds):
            g,y=s.gap(d)
            if g>best+1e-6: best=g; keep=d
            elif _>4: break
            if g<1e-7: # plateau: random mix of a dual direction
                y=y-0; d=s.data(s.B.T@(y)+.1*rng.normal(size=s.nd)*(rng.random(s.nd)<.3)); continue
            d=s.data(s.B.T@y)
        return best
if __name__=='__main__':
    rng=np.random.default_rng(1); t0=time.time()
    for m,N,sec in eval(sys.argv[1]):
        p=Pr(m,N); t=time.time(); n=f=0; b=0
        while time.time()-t<sec: g=p.climb(rng); n+=1; f+=g>1e-5; b=max(b,g)
        print('RESULT m',m,'N',N,'climbs',n,'failing',f,'largest gap',round(b,5),flush=True)
