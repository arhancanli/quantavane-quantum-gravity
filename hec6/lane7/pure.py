"""PURE case on the m-cube: terminals tau at labels x_tau (pendant weight w_tau), positives = the m coordinates, negatives = ALL Z in 2^T.
LP1(c,w): is F-g repairable (c' on cube edges)? returns violation v>=0 and the dual (z,b,P[Z][x]). LP2(dual): best graph for this dual (flow LP), normalised.  Seesaw. v>0 at a pure graph = failure."""
import sys,time,json,itertools,numpy as np,scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.csgraph import maximum_flow
class Cube:
    def __init__(s,m,labs):
        s.m,s.labs,s.t=m,list(labs),len(labs); s.n=1<<m; s.top=s.n-1
        s.ed=[(x,x|1<<i,i) for x in range(s.n) for i in range(m) if not x>>i&1]; s.E=len(s.ed)
        s.a=np.array([e[0] for e in s.ed]); s.b=np.array([e[1] for e in s.ed]); s.dir=np.array([e[2] for e in s.ed]); j=np.arange(s.E)
        s.inc=sp.csr_matrix((np.r_[np.ones(s.E),-np.ones(s.E)],(np.r_[s.a,s.b],np.r_[j,j])),shape=(s.n,s.E))
        s.dirM=sp.csr_matrix((np.ones(s.E),(s.dir,j)),shape=(m,s.E))
    def pend(s,Z):
        R=np.zeros((s.n,s.t))
        for k,x in enumerate(s.labs):
            if Z>>k&1: R[s.top,k]+=1; R[x,k]-=1
            else: R[x,k]+=1; R[0,k]-=1
        return sp.csr_matrix(R)
    def cutF(s,c,w,SC=10**7):
        F=np.zeros(1<<s.t); ci=np.rint(c*SC).astype(int); wi=np.rint(w*SC).astype(int); n=s.n
        B=np.zeros((n,n),dtype=np.int32)
        for (x,y,_),v in zip(s.ed,ci): B[x,y]+=v; B[y,x]+=v
        for Z in range(1<<s.t):
            M=B.copy()
            for k,x in enumerate(s.labs):
                if Z>>k&1: M[s.top,x]+=wi[k]
                else: M[x,0]+=wi[k]
            F[Z]=maximum_flow(sp.csr_matrix(M),s.top,0).flow_value/SC
        return F
    def LP1(s,F,g,w,XF):
        NZ=1<<s.t; E,t,m=s.E,s.t,s.m; nv=E+m+NZ*(E+t); I=sp.identity(E)
        rows=[sp.hstack([s.dirM,-sp.identity(m),sp.csr_matrix((m,NZ*(E+t)))])]
        bigI=sp.block_diag([sp.hstack([I,sp.csr_matrix((E,t))])]*NZ); C=sp.vstack([I]*NZ); z=sp.csr_matrix((NZ*E,m))
        rows+=[sp.hstack([-C,z,bigI]),sp.hstack([-C,z,-bigI])]; rhs=np.r_[XF-g,np.zeros(2*NZ*E)]
        eq=sp.block_diag([sp.hstack([s.inc,s.pend(Z)]) for Z in range(NZ)]); Aeq=sp.hstack([sp.csr_matrix((NZ*s.n,E+m)),eq]).tocsr()
        be=np.zeros(NZ*s.n); be[s.top::s.n]=F-g; be[0::s.n]=-(F-g)
        obj=np.zeros(nv); obj[E:E+m]=1; ub=[(0,None)]*(E+m)+([(None,None)]*E+[(0,v) for v in w])*NZ
        r=linprog(obj,A_ub=sp.vstack(rows).tocsr(),b_ub=rhs,A_eq=Aeq,b_eq=be,bounds=ub,method='highs')
        if r.status!=0: return None
        P=r.eqlin.marginals.reshape(NZ,s.n); P=P-P[:,[0]]
        return r.fun,-r.ineqlin.marginals[:m],P
    def LP2(s,z,P):
        E,t,m,n=s.E,s.t,s.m,s.n; NZ=1<<t; b=P[:,s.top]; Zs=[Z for Z in range(NZ) if b[Z]>1e-9 or Z in(0,NZ-1)]; q=len(Zs); beta=z.sum()-b.sum()
        O=E+t+q; nv=O+q*(E+t)+E; obj=np.zeros(nv); obj[:E]=z@s.dirM
        for k,Z in enumerate(Zs): obj[E+t+k]-=b[Z]
        i0,iT=Zs.index(0),Zs.index(NZ-1); obj[E+t+i0]-=beta/2; obj[E+t+iT]-=beta/2; obj[E:E+t]+=beta/2
        I=sp.identity(E); rows=[]; eqs=[]
        def blk(k,mat,off): return sp.hstack([sp.csr_matrix((mat.shape[0],O+k*(E+t)+off)),mat,sp.csr_matrix((mat.shape[0],nv-O-k*(E+t)-off-mat.shape[1]))])
        cm=sp.hstack([I,sp.csr_matrix((E,nv-E))]); wm=sp.hstack([sp.csr_matrix((t,E)),sp.identity(t),sp.csr_matrix((t,nv-E-t))])
        for k,Z in enumerate(Zs):
            rows+=[blk(k,I,0)-cm,-blk(k,I,0)-cm,blk(k,sp.identity(t),E)-wm]
            eqs.append(blk(k,sp.hstack([s.inc,s.pend(Z)]),0)+sp.csr_matrix(([-1.,1.],([s.top,0],[E+t+k]*2)),shape=(n,nv)))
        rows+=[blk(q,I,0)-cm,-blk(q,I,0)-cm]; W=np.zeros((n,nv))
        for k,x in enumerate(s.labs): W[x,E+k]=1
        eqs.append((blk(q,s.inc,0)+sp.csr_matrix(W)).tocsr()[1:s.top]); nr=np.zeros((1,nv)); nr[0,:E]=1; eqs.append(sp.csr_matrix(nr))
        Aeq=sp.vstack(eqs).tocsr(); be=np.zeros(Aeq.shape[0]); be[-1]=1; Aub=sp.vstack(rows).tocsr()
        r=linprog(obj,A_ub=Aub,b_ub=np.zeros(Aub.shape[0]),A_eq=Aeq,b_eq=be,bounds=[(0,None)]*O+([(None,None)]*E+[(0,None)]*t)*q+[(None,None)]*E,method='highs')
        if r.status!=0: return None
        return r.fun,r.x[:E],r.x[E:E+t]
def seesaw(C,z,P,maxit=12):
    path=[];best=None
    for it in range(maxit):
        r=C.LP2(z,P)
        if r is None: break
        val,c,w=r; F=C.cutF(c,w); g=(F[0]+F[-1]-w.sum())/2; q=C.LP1(F,g,w,C.dirM@c)
        if q is None: break
        v,z2,P2=q; path.append((round(val,5),round(v,5)))
        if best is None or v>best[0]+1e-7: best=(v,c,w,g,z2,P2)
        elif it: break
        if v<1e-6: break
        z,P=z2,P2
    return path,best
