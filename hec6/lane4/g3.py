"""Equivalent finite problem (QG1_LANE4.md section 1). Data p_k: {0,1}^m -> R, z>=0 with sum_k |p_k(x)-p_k(x+e_i)| <= z_i, p(0)=0.
Repair: psi_k monotone, sum_k psi_k increments <= z_i, 2 sum(psi-p)^+ <= a(x)=z(x)-|p(x)|, 2 sum(p-psi)^+ <= a'(x)=z(1-x)-|p(1)-p(x)|.
v(p,z)=least tau with a,a' relaxed by tau*theta(x) at x != 0,1; convex in (p,z); violated iff v>0. Seesaw = maximise a convex function over a polytope."""
import numpy as np, scipy.sparse as sp, highspy, sys, time
class Prob:
    def __init__(s,m,N,zfix=None):
        s.m,s.N=m,N; s.n=n=1<<m; s.zfix=zfix
        s.E=[(x,x|1<<i,i) for x in range(n) for i in range(m) if not x>>i&1]; s.nE=len(s.E)
        s.sz=np.array([[x>>i&1 for i in range(m)] for x in range(n)],float)
        # LP1 vars: u[k,x], v[k,x], tau   (u=v=0 at x=0,1)
        R=[];C=[];V=[];r=0
        u=lambda k,x:k*n+x; v=lambda k,x:N*n+k*n+x; T=2*N*n
        for k in range(N):
            for (x,y,i) in s.E:   # psi(y)-psi(x)>=0 : u-v diff >= -(p(y)-p(x))
                R+=[r]*4;C+=[u(k,y),v(k,y),u(k,x),v(k,x)];V+=[1,-1,-1,1];r+=1
        for (x,y,i) in s.E:       # sum incr <= z_i
            for k in range(N): R+=[r]*4;C+=[u(k,y),v(k,y),u(k,x),v(k,x)];V+=[-1,1,1,-1]
            r+=1
        s.r0=r
        for t in (0,1):
            for x in range(1,n-1):
                for k in range(N): R.append(r);C.append((u if t==0 else v)(k,x));V.append(-2)
                r+=1
        s.A1=sp.csr_matrix((V,(R,C)),shape=(r,T+1)).tolil(); s.nr=r
        s.ub1=np.full(T+1,np.inf)
        for k in range(N):
            for x in (0,n-1): s.ub1[u(k,x)]=0;s.ub1[v(k,x)]=0
        # rhs b1(p,z) = B1 @ (p,z): A1 y + theta tau >= B1 q
        q=lambda k,x:k*n+x; Z=N*n; R=[];C=[];V=[];r=0
        for k in range(N):
            for (x,y,i) in s.E: R+=[r]*2;C+=[q(k,y),q(k,x)];V+=[-1,1];r+=1
        for (x,y,i) in s.E:   # -(dpsi) >= -z_i ; psi=p+u-v => -(du-dv) >= sum dp - z_i
            for k in range(N): R+=[r]*2;C+=[q(k,y),q(k,x)];V+=[1,-1]
            R.append(r);C.append(Z+i);V.append(-1);r+=1
        for x in range(1,n-1):  # -2sum u + tau >= -a(x) = |p|-z(x)
            for k in range(N): R.append(r);C.append(q(k,x));V.append(1)
            for i in range(m):
                if x>>i&1: R.append(r);C.append(Z+i);V.append(-1)
            r+=1
        for x in range(1,n-1):  # -2 sum v + tau >= -a' = |p(1)-p(x)| - z(1-x)
            for k in range(N): R+=[r]*2;C+=[q(k,n-1),q(k,x)];V+=[1,-1]
            for i in range(m):
                if not x>>i&1: R.append(r);C.append(Z+i);V.append(-1)
            r+=1
        s.B1=sp.csr_matrix((V,(R,C)),shape=(r,Z+m)); s.nq=Z+m
        # LP2: q=(p,z), d[k,e]
        R=[];C=[];V=[];r=0; D=Z+m
        for k in range(N):
            for j,(x,y,i) in enumerate(s.E):
                R+=[r]*3;C+=[q(k,y),q(k,x),D+k*s.nE+j];V+=[1,-1,-1];r+=1
                R+=[r]*3;C+=[q(k,y),q(k,x),D+k*s.nE+j];V+=[-1,1,-1];r+=1
        for j,(x,y,i) in enumerate(s.E):
            for k in range(N): R.append(r);C.append(D+k*s.nE+j);V.append(1)
            R.append(r);C.append(Z+i);V.append(-1);r+=1
        s.A2=sp.csr_matrix((V,(R,C)),shape=(r,D+N*s.nE)); s.D=D
        lb=np.zeros(D+N*s.nE); ub=np.full(D+N*s.nE,np.inf)
        for k in range(N): ub[q(k,0)]=0
        if zfix is not None: lb[Z:Z+m]=zfix; ub[Z:Z+m]=zfix
        s.lb2,s.ub2=lb,ub; s.h1=s.h2=None; s.theta=np.ones(2*n)
    def _mk(s,A,lo,up,lb,ub,c):
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        A=A.tocsc(); L=highspy.HighsLp(); L.num_col_=A.shape[1]; L.num_row_=A.shape[0]; L.col_cost_=c; L.col_lower_=lb; L.col_upper_=ub; L.row_lower_=lo; L.row_upper_=up
        L.a_matrix_.format_=highspy.MatrixFormat.kColwise; L.a_matrix_.start_=A.indptr; L.a_matrix_.index_=A.indices; L.a_matrix_.value_=A.data.astype(float); h.passModel(L); return h
    def settheta(s,th):
        A=s.A1.copy(); T=A.shape[1]-1
        for j in range(s.nr-s.r0): A[s.r0+j,T]=th[j]
        c=np.zeros(T+1);c[T]=1; lb=np.zeros(T+1);lb[T]=-np.inf
        s.h1=s._mk(sp.csr_matrix(A),np.full(s.nr,-np.inf),np.full(s.nr,np.inf),lb,s.ub1,c)
    def val(s,q):
        b=s.B1@q
        for i in range(s.nr): s.h1.changeRowBounds(i,float(b[i]),np.inf)
        s.h1.run(); o=s.h1.getSolution(); return s.h1.getInfo().objective_function_value,np.array(o.row_dual),np.array(o.col_value)
    def best(s,g):
        if s.h2 is None:
            R=s.A2.shape[0]; s.h2=s._mk(s.A2,np.full(R,-np.inf),np.zeros(R),s.lb2,s.ub2,np.zeros(s.A2.shape[1]))
            if s.zfix is None: s.h2.addRow(1.0,1.0,s.m,np.arange(s.N*s.n,s.nq,dtype=np.int32),np.ones(s.m))
        for j in range(s.nq): s.h2.changeColCost(j,-float(g[j]))
        s.h2.run(); return np.array(s.h2.getSolution().col_value)[:s.nq]
    def climb(s,rng,it=60):
        s.settheta(rng.exponential(size=s.nr-s.r0)+.05); q=s.best(rng.normal(size=s.nq)); old=-9
        for _ in range(it):
            v,y,_c=s.val(q)
            if v<old+1e-9: break
            old=v; q=s.best(s.B1.T@y)
        return old,q
def show(s,q):
    p=q[:s.N*s.n].reshape(s.N,s.n); z=q[s.N*s.n:]; return p,z
if __name__=='__main__':
    m,N,sec,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); zf=np.ones(m) if len(sys.argv)>5 and sys.argv[5]=='1' else None
    P=Prob(m,N,zf); rng=np.random.default_rng(seed); t0=time.time(); H=[];n=0;bq=None
    while time.time()-t0<sec:
        v,q=P.climb(rng);n+=1;H.append(v)
        if v>1e-6 and (bq is None or v>bq[0]): bq=(v,q)
    H=np.array(H); print(f'RESULT m={m} N={N} z1={zf is not None} climbs={n} hits={(H>1e-6).sum()} max={H.max():.4g} zero={(abs(H)<1e-6).sum()} {time.time()-t0:.0f}s',flush=True)
    if bq is not None: np.save(f'hit_{m}_{N}.npy',bq[1]); p,z=show(P,bq[1]); print('z',np.round(z,3)); print(np.round(p/max(z.max(),1e-9),3)[:, :])
