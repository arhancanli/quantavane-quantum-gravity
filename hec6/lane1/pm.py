"""K-local problem on the m-cube. A=all ones, B=0. c on cube edges, w on inner points W.
LHS sets: coordinate halfspaces H_i.  Find c'>=0 on cube edges: c'(dU)>=c^w(U)-g (all U with A in, B out), c'(dV)>=w(V) (V inner), c'(dH_i)<=c(dH_i)-g."""
import numpy as np, highspy, sys
class Cube:
    def __init__(s,m):
        s.m=m; s.n=1<<m; s.A=s.n-1; s.B=0; s.inner=list(range(1,s.n-1)); k=len(s.inner); s.k=k
        s.E=[(x,x^(1<<i)) for x in range(s.n) for i in range(m) if x>>i&1]; s.dirs=[[i for i in range(m) if x>>i&1 and (x^(1<<i))==y][0] for x,y in s.E]
        N=1<<k; a=np.arange(N,dtype=np.int64); s.bit=np.stack([(a>>j&1) for j in range(k)],1).astype(np.int8)   # inner membership
        def side(x,ab):   # ab: value of A,B
            if x==s.A: return np.full(N,ab[0],np.int8)
            if x==s.B: return np.full(N,ab[1],np.int8)
            return s.bit[:,x-1]
        s.D1=np.stack([side(x,(1,0))^side(y,(1,0)) for x,y in s.E],1).astype(np.float32)  # cuts separating A|B
        s.D0=np.stack([side(x,(0,0))^side(y,(0,0)) for x,y in s.E],1).astype(np.float32)  # inner V
        s.H=[sum(1<<(x-1) for x in s.inner if x>>i&1) for i in range(m)]
    def conv(s,f,w):
        f=f.copy(); N=len(f); idx=np.arange(N)
        for j in range(s.k): f=np.minimum(f,f[idx^(1<<j)]+w[j])
        return f
    def data(s,c,w):
        cu=s.D1@c; f=s.conv(cu,w); wV=s.bit@w; c0=s.D0@c
        SA=f[0]; SB=f[-1]; SAB=w.sum(); g=(SA+SB-SAB)/2
        ok=(c0>=wV-1e-6).all() and all(abs(f[h]-cu[h])<1e-6 for h in s.H)
        return dict(cu=cu,f=f,wV=wV,c0=c0,g=g,ok=ok)
    def solve(s,c,w,tol=1e-5):
        d=s.data(c,w); g=d['g']; r1=d['f']-g; r0=d['wV']; M=len(s.E)
        h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
        for e in range(M): h.addVar(0,inf)
        h.addVar(0,inf); h.changeColCost(M,1.0)
        for i,hh in enumerate(s.H):
            idx=np.nonzero(s.D1[hh])[0].astype(np.int32); h.addRow(-inf,float(d['cu'][hh]-g),len(idx),idx,np.ones(len(idx)))
        for it in range(200):
            h.run(); x=np.array(h.getSolution().col_value); cp=x[:M]; t=x[M]
            if t>tol*10 and it>0 and False: break
            v1=r1-s.D1@cp-t; v0=r0-s.D0@cp-t; new=0
            for v,D,r in ((v1,s.D1,r1),(v0,s.D0,r0)):
                top=np.argsort(-v)[:25]
                for u in top:
                    if v[u]>tol:
                        idx=np.nonzero(D[u])[0]; h.addRow(float(r[u]),inf,len(idx)+1,np.append(idx,M).astype(np.int32),np.ones(len(idx)+1)); new+=1
            if not new: break
        return t/max(g,1e-12),g,cp,d
    def project(s,c,w,rng,iters=60):
        """make (c,w) feasible: raise c minimally by LP so that H_i are min and w(V)<=c(V)"""
        M=len(s.E); h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
        # variables c>=0,w in [0,w0]; maximise random positive objective near given point: minimise L1 distance
        nv=M+s.k; x0=np.concatenate([c,w])
        for j in range(nv): h.addVar(0,inf)
        for j in range(nv): h.addVar(0,inf); h.changeColCost(nv+j,1.0+0.1*rng.random()); 
        for j in range(nv):
            if x0[j]==0: h.changeColBounds(j,0,0)
            h.addRow(float(-x0[j]),inf,2,np.array([j,nv+j],np.int32),np.array([-1.,1.])); h.addRow(float(x0[j]),inf,2,np.array([j,nv+j],np.int32),np.array([1.,1.]))
        for it in range(iters):
            h.run(); x=np.array(h.getSolution().col_value); c=x[:M]; w=x[M:nv]; new=0
            cu=s.D1@c; c0=s.D0@c; wV=s.bit@w
            v=wV-c0
            for u in np.argsort(-v)[:10]:
                if v[u]>1e-6:
                    row=np.concatenate([s.D0[u],-s.bit[u].astype(float)]); idx=np.nonzero(row)[0].astype(np.int32); h.addRow(0,inf,len(idx),idx,row[idx].astype(float)); new+=1
            for hh in s.H:
                dif=(s.bit!=s.bit[hh]).astype(np.float32); v=cu[hh]-cu-dif@w
                for u in np.argsort(-v)[:6]:
                    if v[u]>1e-6:
                        row=np.concatenate([s.D1[u]-s.D1[hh],dif[u]]); idx=np.nonzero(row)[0].astype(np.int32); h.addRow(0,inf,len(idx),idx,row[idx].astype(float)); new+=1
            if not new: return np.round(c,7),np.round(w,7)
        return None
if __name__=='__main__':
    m=int(sys.argv[1]); seed=int(sys.argv[2]); trials=int(sys.argv[3]); W=[int(z) for z in sys.argv[4].split(',')] if len(sys.argv)>4 else None
    Q=Cube(m); rng=np.random.default_rng(seed); best=0; cnt=0; bad=0; import time; t0=time.time()
    W=W or Q.inner
    for tr in range(trials):
        c=rng.integers(0,4,len(Q.E))*(rng.random(len(Q.E))<rng.uniform(.4,1)); w=np.zeros(Q.k)
        for x in W: w[x-1]=rng.integers(0,4)*(rng.random()<.9)
        p=Q.project(c.astype(float),w,rng)
        if p is None: continue
        c,w=p; d=Q.data(c,w)
        if d['g']<=1e-6 or not d['ok']: continue
        r,g,cp,_=Q.solve(c,w); cnt+=1
        if r>1e-3:
            bad+=1
            if r>best: best=r; print('bad',tr,round(r,4),'g',round(g,3),'c',{(format(x,f'0{m}b'),format(y,f'0{m}b')):round(float(z),3) for (x,y),z in zip(Q.E,c) if z>0},'w',{format(x,f'0{m}b'):round(float(w[x-1]),3) for x in Q.inner if w[x-1]>0},flush=True)
    print('RESULT m',m,'W',W,'tested',cnt,'bad',bad,'best',best,round(time.time()-t0,1),'s')
