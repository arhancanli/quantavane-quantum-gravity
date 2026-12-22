"""PURE case, cut-based (fast). Same meaning as pure.py. All regions Z in 2^T negative, the m coordinates positive."""
import sys,time,ctypes,pickle,numpy as np,os
from scipy.optimize import linprog
L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'mc.so')); L.abcut.restype=ctypes.c_longlong
pt=lambda a:a.ctypes.data_as(ctypes.c_void_p); SC=10**9
class Cube:
    def __init__(s,m,labs,Zs=None):
        s.m,s.labs,s.t=m,list(labs),len(labs); s.n=1<<m; s.top=s.n-1; s.NZ=1<<s.t
        s.ed=[(x,x|1<<i,i) for x in range(s.n) for i in range(m) if not x>>i&1]; s.E=len(s.ed); e=np.array(s.ed,np.int32); s.a,s.b,s.dir=[e[:,j].copy() for j in range(3)]
        s.l=np.array(labs,np.int32); s.Z=np.arange(s.NZ,dtype=np.int32); s.D=(s.dir[None,:]==np.arange(m)[:,None]).astype(float); s.zb=((s.Z[:,None]>>np.arange(s.t))&1)
    def side(s,masks): return ((np.asarray(masks,np.uint64)[:,None]>>np.arange(s.n,dtype=np.uint64))&np.uint64(1)).astype(float)
    def cuts(s,c,w):
        ci=np.rint(np.maximum(c,0)*SC).astype(np.int64); wi=np.rint(np.maximum(w,0)*SC).astype(np.int64); v=np.zeros(s.NZ,np.int64); mk=np.zeros(s.NZ,np.uint64)
        L.cuts(s.n,s.E,pt(s.a),pt(s.b),pt(ci),s.t,pt(s.l),pt(wi),s.NZ,pt(s.Z),pt(v),pt(mk)); return v/SC,s.side(mk)
    def ab(s,c,w):
        ci=np.rint(np.maximum(c,0)*SC).astype(np.int64); wi=np.rint(np.maximum(w,0)*SC).astype(np.int64); mk=np.zeros(1,np.uint64)
        v=L.abcut(s.n,s.E,pt(s.a),pt(s.b),pt(ci),s.t,pt(s.l),pt(wi),pt(mk)); return v/SC,s.side(mk)[0]
    def erow(s,U): return np.abs(U[...,s.a]-U[...,s.b])           # cube edges cut
    def mism(s,U,Z): return np.abs(U[...,s.l]-s.zb[Z])            # terminals on the wrong side
    def LP1(s,F,g,w,XF,U0):
        """min sum s_i: c'(dH_i)<=XF-g+s_i; every cut of Z >= F(Z)-g"""
        E,m=s.E,s.m; act=[(Z,U0[Z]) for Z in range(s.NZ)]; seen=set((Z,U0[Z].tobytes()) for Z in range(s.NZ)); obj=np.r_[np.zeros(E),np.ones(m)]
        base=np.hstack([s.D,-np.eye(m)])
        for it in range(200):
            Zs=np.array([a[0] for a in act]); U=np.array([a[1] for a in act]); er=s.erow(U); rhs=F[Zs]-g-(s.mism(U,Zs)*w).sum(1)
            A=np.vstack([base,np.hstack([-er,np.zeros((len(act),m))])]); b=np.r_[XF-g,-rhs]
            r=linprog(obj,A_ub=A,b_ub=b,bounds=[(0,None)]*(E+m),method='highs')
            if r.status!=0: return None
            v,Us=s.cuts(r.x[:E],w); new=0
            for Z in range(s.NZ):
                if v[Z]<F[Z]-g-1e-8 and (Z,Us[Z].tobytes()) not in seen: seen.add((Z,Us[Z].tobytes())); act.append((Z,Us[Z])); new+=1
            if not new: break
        y=-r.ineqlin.marginals; z=y[:m]; P=np.zeros((s.NZ,s.n)); 
        for q,(Z,U_) in zip(y[m:],act): P[Z]+=q*U_
        return r.fun,z,P
    def LP2(s,z,P,U0,extra=None):
        """best graph for the dual (z,P): min z.c(dH)+sum d w - sum b F(Z) - beta g, normalised total c = 1, S(AB)=w(T)"""
        E,t=s.E,s.t; b=P[:,s.top]; full=s.NZ-1; Zs=[Z for Z in range(s.NZ) if b[Z]>1e-9 or Z in(0,full)]; J={Z:E+t+k for k,Z in enumerate(Zs)}; nv=E+t+len(Zs); beta=z.sum()-b.sum()
        obj=np.zeros(nv); obj[:E]=z@s.D; d=np.abs(P[:,s.l]-b[:,None]*s.zb).sum(0); obj[E:E+t]=d+beta/2
        for Z in Zs: obj[J[Z]]-=b[Z]
        obj[J[0]]-=beta/2; obj[J[full]]-=beta/2
        if extra is not None: obj[:E]+=extra
        act=[(Z,U0[Z]) for Z in Zs]; seen=set((Z,U0[Z].tobytes()) for Z in Zs); ends=np.zeros(s.n); ends[0]=ends[s.top]=1; ab=[ends]
        for it in range(200):
            R=np.zeros((len(act)+len(ab),nv)); 
            Z_=np.array([a[0] for a in act]); U=np.array([a[1] for a in act]); R[:len(act),:E]=-s.erow(U); R[:len(act),E:E+t]=-s.mism(U,Z_); R[np.arange(len(act)),[J[q] for q in Z_]]+=1
            V=np.array(ab); R[len(act):,:E]=-s.erow(V); R[len(act):,E:E+t]=1-V[:,s.l]
            r=linprog(obj,A_ub=R,b_ub=np.zeros(len(R)),A_eq=np.r_[np.ones(E),np.zeros(nv-E)][None],b_eq=[1],bounds=[(0,None)]*nv,method='highs')
            if r.status!=0: return None
            c,w=r.x[:E],r.x[E:E+t]; v,Us=s.cuts(c,w); new=0
            for Z in Zs:
                if r.x[J[Z]]>v[Z]+1e-8 and (Z,Us[Z].tobytes()) not in seen: seen.add((Z,Us[Z].tobytes())); act.append((Z,Us[Z])); new+=1
            va,Va=s.ab(c,w)
            if va<w.sum()-1e-8 and not any((Va==q).all() for q in ab): ab.append(Va); new+=1
            if not new: break
        return r.fun,c,w
    def test(s,c,w):
        F,U=s.cuts(c,w); g=(F[0]+F[-1]-w.sum())/2; q=s.LP1(F,g,w,s.D@c,U); return F,U,g,q
    def seesaw(s,z,P,U,maxit=15,extra=None):
        path=[];best=None
        for it in range(maxit):
            r=s.LP2(z,P,U,extra)
            if r is None: break
            val,c,w=r; F,U,g,q=s.test(c,w)
            if q is None: break
            v,z2,P2=q; path.append((round(val,5),round(v,5)))
            if best is None or v>best[0]+1e-7: best=(v,c,w,g,z2,P2)
            elif it: break
            if v<1e-6: break
            z,P=z2,P2; extra=None
        return path,best
def start(C,rng):
    c=rng.integers(0,3,C.E)*(rng.random(C.E)<rng.choice([.4,.6,.8]))*1.; w=rng.integers(1,3,C.t)*1.; F,U=C.cuts(c,w)
    return C.LP1(F,rng.uniform(0.3,1)*F.min()/2+0.2,w,C.D@c,U),U
def run(C,rng,secs,maxst=10**9,verbose=False):
    t0=time.time(); st=used=hit=0; best=(0,)
    while time.time()-t0<secs and st<maxst:
        st+=1; q,U=start(C,rng)
        if q is None or q[0]<1e-6: continue
        used+=1; path,b=C.seesaw(q[1],q[2],U)
        if b and b[0]>1e-6:
            hit+=1
            if b[0]>best[0]+1e-7: best=b; verbose and print(st,path,flush=True)
    return st,used,hit,best
if __name__=='__main__':
    labs=[int(x) for x in sys.argv[1].split(',')]; m=int(sys.argv[4]); C=Cube(m,labs); t0=time.time(); st,used,hit,best=run(C,np.random.default_rng(int(sys.argv[2])),float(sys.argv[3]),verbose=True)
    print('labs',labs,'m',m,'starts',st,'used',used,'hits',hit,'best',round(best[0],5),'secs',round(time.time()-t0,1))
    if len(best)>1: pickle.dump((m,labs)+best,open('pc_%s.pkl'%sys.argv[1].replace(',','_'),'wb'))
