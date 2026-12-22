"""Counterexample search for fixed positive regions AX_1..AX_m. Graph = weights c on the (m+1)-cube: bits [v in U_i], last bit [v in K].
A=(1..1,1), B=(0..0,1), other terminal j at (label_j,0). Step 1: c fixed, LP for c' extracting the Bell pair with only AX_i, AB bounded
above; its dual is a VALID inequality e' (LHS in {AX_i, AB}). Step 2: e' fixed, LP for the graph minimising e' minus its Bell part.
A negative optimum in step 2 is a non-superbalanced inequality."""
import sys,time,itertools; import numpy as np, highspy, scipy.sparse as sp; from scipy.sparse.csgraph import maximum_flow
inf=highspy.kHighsInf; SC=10**5; BIG=10**8
class Prob:
    def __init__(s,labels,m=4):                       # labels: tuple of m-bit ints, one per other terminal; the last one is the purifier
        s.m=m; s.t=len(labels); nb=m+1; s.n=1<<nb; K=1<<m; s.E=[(v,v|1<<i,i) for v in range(s.n) for i in range(nb) if not v>>i&1]
        s.Ei=np.array([e[0] for e in s.E]); s.Ej=np.array([e[1] for e in s.E]); s.dir=np.array([e[2] for e in s.E]); s.M=len(s.E)
        s.term=[K|(K-1),K]+[l for l in labels]; s.N=s.t+1; s.q=(1<<s.N)-1   # terminals A,B,C..; last is purifier; regions = masks over first N
        s.sep=np.array([0]+[(r&1)!=(r>>1&1) for r in range(1,s.q+1)]); s.ok=[True]+[s._consistent(r) for r in range(1,s.q+1)]
    def _consistent(s,r):                             # terminals sharing a cube vertex cannot be separated: merge impossible, so skip that region
        side={}
        for i,v in enumerate(s.term):
            b=(r>>i&1) if i<s.N else 0
            if side.setdefault(v,b)!=b: return False
        return True
    def mincuts(s,c,regs):
        W=np.zeros((s.n+2,s.n+2),dtype=np.int64); w=np.rint(np.maximum(c,0)*SC).astype(np.int64); W[s.Ei,s.Ej]=w; W[s.Ej,s.Ei]=w; val={}; cut={}
        for r in regs:
            C=W.copy()
            for i,v in enumerate(s.term):
                if i<s.N and r>>i&1: C[s.n,v]=BIG
                else: C[v,s.n+1]=BIG
            f=maximum_flow(sp.csr_matrix(C.astype(np.int32)),s.n,s.n+1); val[r]=f.flow_value/SC; rs=(C-f.flow.toarray())>0; L=[]
            for src,mat in((s.n,rs),(s.n+1,rs.T)):
                re=np.zeros(s.n+2,bool); re[src]=True; fr=re.copy()
                while fr.any(): fr=mat[fr].any(0)&~re; re|=fr
                L.append(re[:s.n] if src==s.n else ~re[:s.n])
            cut[r]=L
        return val,cut
    def step1(s,c,maxit=150):
        regs=[r for r in range(1,s.q+1) if s.ok[r]]; S,_=s.mincuts(c,regs); D=np.array([c[s.dir==i].sum() for i in range(s.m+1)]); g=(S[1]+S[2]-D[s.m])/2
        if g<=1e-6: return None
        T={r:S[r]-g*s.sep[r] for r in regs}; up=D-g; up[s.m]=D[s.m]; h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        for _ in range(s.M): h.addVar(0,inf)
        h.addVar(0,inf); h.changeColCost(s.M,1.0)
        for i in range(s.m+1): k=np.append(np.nonzero(s.dir==i)[0],s.M).astype(np.int32); h.addRow(-inf,float(up[i]),len(k),k,np.append(np.ones(len(k)-1),-1.0))
        rows=[]; seen=set()
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); t=x[s.M]; V,C=s.mincuts(x[:s.M],regs); new=0
            for r in regs:
                if V[r]<T[r]-1e-4:
                    for z in C[r]:
                        key=(r,z.tobytes())
                        if key not in seen: seen.add(key); k=np.nonzero(z[s.Ei]!=z[s.Ej])[0].astype(np.int32); h.addRow(float(T[r]),inf,len(k),k,np.ones(len(k))); rows.append(r); new+=1
            if not new: break
        du=np.array(h.getSolution().row_dual); z=np.maximum(-du[:s.m+1],0); b={}
        for r,y in zip(rows,du[s.m+1:]):
            if y>1e-9: b[r]=b.get(r,0)+y
        return t/g,z,b,g
    def step2(s,z,b,maxit=150,rng=None):
        bell=sum(z[:s.m])-sum(y for r,y in b.items() if s.sep[r]); zz=z.copy(); zz[s.m]+=bell/2; bb=dict(b); bb[1]=bb.get(1,0)+bell/2; bb[2]=bb.get(2,0)+bell/2; R=sorted(bb)
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        for e in range(s.M): h.addVar(0,inf); h.changeColCost(e,float(zz[s.dir[e]])+(1e-6*rng.random() if rng else 0))
        for r in R: h.addVar(0,inf); h.changeColCost(s.M+R.index(r),-float(bb[r]))
        h.addRow(-inf,1.0*s.M,s.M,np.arange(s.M,dtype=np.int32),np.ones(s.M)); seen=set()
        def add(r,zc):
            key=(r,zc.tobytes())
            if key in seen: return 0
            seen.add(key); k=np.append(np.nonzero(zc[s.Ei]!=zc[s.Ej])[0],s.M+R.index(r)).astype(np.int32); h.addRow(-inf,0.0,len(k),k,np.append(-np.ones(len(k)-1),1.0)); return 1
        for r in R: v=np.zeros(s.n,bool); v[[s.term[i] for i in range(s.N) if r>>i&1]]=True; add(r,v)
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); V,C=s.mincuts(x[:s.M],R); new=sum(add(r,zc) for r in R if V[r]<x[s.M+R.index(r)]-1e-3 for zc in C[r])
            if not new: break
        return h.getInfo().objective_function_value/s.M,x[:s.M],bell
    def climb(s,rng,rounds=12):
        c=rng.random(s.M)*(rng.random(s.M)<rng.choice([.4,.7,1])); best=0; hist=[]
        for _ in range(rounds):
            r=s.step1(c)
            if r is None: return best,hist,None
            gap,z,b,g=r; hist.append(round(gap,4))
            if gap>best+1e-4: best=gap; keep=(c.copy(),z,b,gap)
            elif len(hist)>1: break
            if gap<1e-4: break
            v,c,_=s.step2(z,b,rng=rng)
            if v>-1e-7: break
        return best,hist,(keep if best>1e-3 else None)
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); lab=lambda *X:[sum(1<<i for i,x in enumerate(X) if p in x) for p in 'CDEFGO']
    p=Prob(lab('CDE','EGO','DFO','CFG')); print('t=6 K4 pattern (known to fail): cube',p.n,'edges',p.M,flush=True); k=0
    while time.time()-t0<float(sys.argv[2]): b,hist,_=p.climb(rng); k+=1; print('  start',k,'best gap/g',round(b,4),hist,f'{time.time()-t0:.0f}s',flush=True)
