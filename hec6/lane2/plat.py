"""Plateau walk for QG1. State = (graph c on the 5-cube, valid inequality e' with Bell value 1). LHS regions only AX_1..AX_m (m=4), AB.
h(e',c) = e'(S_c) - g(c).  h<0 is a failure (e' valid, not superbalanced).  Earlier alternation stopped at the plateau h=0; here each
step picks a RANDOM point of the optimal face: e' from c + eps*random graph, then c from e' with a small random reward on edges.
Row pools (cuts) are kept between steps, only bounds/costs change."""
import sys,time,ctypes,os,pickle,json; import numpy as np, highspy
inf=highspy.kHighsInf; L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libmc5.dylib')); SC=10**7
P=lambda a,t:a.ctypes.data_as(ctypes.POINTER(t))
E=[(v,v|1<<i,i) for v in range(32) for i in range(5) if not v>>i&1]; Ei=np.array([e[0] for e in E]); Ej=np.array([e[1] for e in E]); DIR=np.array([e[2] for e in E]); M=80
IX={(a,b):k for k,(a,b,_) in enumerate(E)}
def crossing(masks): m=np.asarray(masks,dtype=np.int64)[:,None]; return ((m>>Ei)&1)!=((m>>Ej)&1)
def newlp():
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); h.setOptionValue('primal_feasibility_tolerance',1e-9); h.setOptionValue('dual_feasibility_tolerance',1e-9); return h
class Q:
    def __init__(s,labels):                      # labels: 4-bit label of each other terminal; last one is the purifier
        s.labels=list(labels); s.t=len(labels); s.N=s.t+1; s.term=[31,16]+list(labels); R=[]
        for r in range(1,1<<s.N):
            a=sum(1<<s.term[i] for i in range(s.N) if r>>i&1); b=sum(1<<s.term[i] for i in range(s.N+1) if not(i<s.N and r>>i&1)); R.append((r,a,b))
        s.regs=np.array([x[0] for x in R]); s.src=np.array([x[1] for x in R],dtype=np.uint32); s.snk=np.array([x[2] for x in R],dtype=np.uint32); s.sep=np.array([((r&1)!=(r>>1&1))*1.0 for r in s.regs]); s.nr=len(R)
        s.reset()
    def reset(s):
        h=newlp()
        for _ in range(M): h.addVar(0,inf)
        h.addVar(-inf,inf); h.changeColCost(M,-1.0)
        for i in range(5): k=np.nonzero(DIR==i)[0]; h.addRow(-inf,0.0,17 if i<4 else 16,np.append(k,M)[:17 if i<4 else 16].astype(np.int32),np.ones(17 if i<4 else 16))
        s.h1=h; s.rr=[]; s.seen1=set()
        h=newlp()
        for _ in range(M): h.addVar(0,inf)
        for _ in range(s.nr): h.addVar(0,inf)
        h.addRow(-inf,1.0,M,np.arange(M,dtype=np.int32),np.ones(M)); s.h2=h; s.seen2=set()
        s.add(1,np.arange(s.nr),s.src); s.add(1,np.arange(s.nr),~s.snk); s.add(2,np.arange(s.nr),s.src); s.add(2,np.arange(s.nr),~s.snk)
    def mincuts(s,c,idx=None):
        w=np.rint(np.maximum(c,0)*SC).astype(np.int64); src=s.src if idx is None else s.src[idx]; snk=s.snk if idx is None else s.snk[idx]; n=len(src); v=np.zeros(n,np.int64); a=np.zeros(n,np.uint32); b=np.zeros(n,np.uint32)
        L.mincuts(P(w,ctypes.c_longlong),n,P(np.ascontiguousarray(src),ctypes.c_uint32),P(np.ascontiguousarray(snk),ctypes.c_uint32),P(v,ctypes.c_longlong),P(a,ctypes.c_uint32),P(b,ctypes.c_uint32)); return v/SC,a,b
    def add(s,which,idx,masks,S=None):
        seen=s.seen1 if which==1 else s.seen2; new=[]
        for i,z in zip(idx,masks):
            k=(int(i),int(z))
            if k not in seen: seen.add(k); new.append(k)
        if not new: return 0
        X=crossing([z for _,z in new]); st=[]; ind=[]; val=[]; lo=[]; up=[]
        for (i,z),x in zip(new,X):
            k=np.nonzero(x)[0]; st.append(sum(map(len,ind)));
            if which==1: 
                sp=s.sep[i]; ind.append(np.append(k,M) if sp else k); val.append(np.ones(len(ind[-1]))); lo.append(S[i] if S is not None else -inf); up.append(inf); s.rr.append(i)
            else: ind.append(np.append(k,M+i)); val.append(np.append(-np.ones(len(k)),1.0)); lo.append(-inf); up.append(0.0)
        ind=np.concatenate(ind).astype(np.int32); (s.h1 if which==1 else s.h2).addRows(len(new),np.array(lo,float),np.array(up,float),len(ind),np.array(st,dtype=np.int32),ind,np.concatenate(val)); return len(new)
    def extract(s,c,tol=1e-6,maxit=150):
        """largest lam with S_c - lam*Bell kept (upper bounds only on AX_i, AB). returns lam,g,z,b (z,b = valid inequality, Bell value 1)"""
        S,_,_=s.mincuts(c); D=np.array([c[DIR==i].sum() for i in range(5)]); g=(S[0]+S[1]-D[4])/2; h=s.h1
        if len(s.rr)>6000: s.reset(); h=s.h1
        for i in range(5): h.changeRowBounds(i,-inf,float(D[i]))
        nr=len(s.rr); h.changeRowsBounds(nr,np.arange(5,5+nr,dtype=np.int32),S[np.array(s.rr)],np.full(nr,inf)); ok=False
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); lam=x[M]; V,a,b=s.mincuts(x[:M]); bad=np.nonzero(V+lam*s.sep<S-tol)[0]
            if len(bad)==0: ok=True; break
            if s.add(1,np.concatenate([bad,bad]),np.concatenate([a[bad],b[bad]]),S)==0: ok=True; break
        du=np.array(h.getSolution().row_dual); z=np.abs(du[:5]); b=np.zeros(s.nr); np.add.at(b,np.array(s.rr),np.abs(du[5:])); b[b<1e-10]=0
        return lam,g,z,b,ok
    def worst(s,z,b,reward,tol=1e-6,maxit=150):
        """min over graphs with total weight <=1 of e'(S_c)-g(c) - reward.c ; returns true h, c"""
        h=s.h2
        if len(s.seen2)>8000: s.reset(); h=s.h2
        zz=z.copy(); zz[4]+=.5; bb=b.copy(); bb[0]+=.5; bb[1]+=.5; cost=np.concatenate([zz[DIR]-reward,-bb]); h.changeColsCost(M+s.nr,np.arange(M+s.nr,dtype=np.int32),cost); R=np.nonzero(bb>0)[0]
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); c=x[:M]; V,a,bb_=s.mincuts(c,R); bad=np.nonzero(V<x[M+R]-tol)[0]
            if len(bad)==0: break
            if s.add(2,np.concatenate([R[bad],R[bad]]),np.concatenate([a[bad],bb_[bad]]))==0: break
        return float(zz[DIR]@c-bb[R]@V),c
def rgraph(rng):
    c=rng.random(M)*(rng.random(M)<rng.choice([.15,.3,.5,.8])); 
    for i in range(5): c[DIR==i]*=rng.choice([.3,1,2])
    return c/max(c.sum(),1e-9)
def walk(q,rng,steps,eps1=.05,eps2=.01,log=None):
    c=rgraph(rng)
    for k in range(steps):
        lam,g,z,b,ok=q.extract(c+eps1*rgraph(rng)); 
        rw=eps2*rng.random(M)*(rng.random(M)<rng.choice([.2,.5,1])); h,c=q.worst(z,b,rw)
        if log is not None: log.append((round(lam-g,4),round(h,5)))
        if h<-1e-4: return k+1,h,c,z,b
    return None
lab=lambda Ps,*X:[sum(1<<i for i,x in enumerate(X) if q in x) for q in Ps]
K4=[3,5,9,6,10,12]                                # six terminals at the six two-element labels
if __name__=='__main__':
    seed=int(sys.argv[1]); sec=float(sys.argv[2]); L6=eval(sys.argv[3]) if len(sys.argv)>3 else K4; rng=np.random.default_rng(seed); q=Q(L6); t0=time.time(); n=hit=st=0
    while time.time()-t0<sec:
        log=[]; r=walk(q,rng,30,eps1=rng.choice([.02,.1,.4]),eps2=rng.choice([.003,.01,.03]),log=log); n+=1; st+=len(log)
        if r: hit+=1
        if n<=3 or r: print('walk',n,'hit' if r else 'no',log[-4:],f'{time.time()-t0:.1f}s steps {st}',flush=True)
    print('RESULT',L6,'walks',n,'steps',st,'hits',hit,f'{time.time()-t0:.0f}s')
