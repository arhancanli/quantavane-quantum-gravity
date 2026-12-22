"""fewest terminals: alternate graph LP (given p) and data LP (given graph), removing pendant weights one by one (cap 0, or halving). usage drop.py N cpu seed certfiles..."""
import sys,json,time; from cert import *
def setup(m,N,lab,sig):
    """graph LP with changeable costs/caps"""
    pass
def datalp(P,lab,sig,E,cc,ww,S,g0):    # maximise violation over (p,z)
    m,n,N=P.m,P.n,P.N; Z=N*n; h=P.h2; g=np.zeros(P.nq)
    for e,(x,y,i) in enumerate(E): g[Z+i]-=cc[e]
    for l,s,w in zip(lab,sig,ww):
        for k in range(N):
            if s[k]: g[k*n+n-1]-=w; g[k*n+l]+=w      # |p-b| = b-p
            else: g[k*n+l]-=w
    for k in range(N): g[k*n+n-1]+=S[k]-g0
    g[Z:Z+m]+=g0
    return P.best(g)
def climb(P,lab,sig,q,cap,it=5,tl=1e9):
    N,n,m=P.N,P.n,P.m; v=0
    for _ in range(it):
        p=q[:N*n].reshape(N,n); z=q[N*n:]; r=glp(m,N,z,p,p[:,-1],lab,sig,cap); v,E,cc,ww,S=r
        if v>1e-6 or time.process_time()>tl: return v,q,r
        g0=(S[N]+S[N+1]-ww.sum())/2; q=datalp(P,lab,sig,E,cc,ww,S,g0)
    return v,q,r
import inspect,re
src=inspect.getsource(graphlp).replace('def graphlp(m,N,z,p,b,lab,sig)','def glp(m,N,z,p,b,lab,sig,cap)').replace("    g=np.zeros(nv)\n","    h.changeColsBounds(t,np.arange(nE,ne,dtype=np.int32),np.zeros(t),np.array(cap,float)); g=np.zeros(nv)\n",1).replace("return g@x,E,x[:nE],x[nE:ne]","return g@x,E,x[:nE],x[nE:ne],[x[val(j)] for j in range(nc)]")
exec(src)
if __name__=='__main__':
    cpu=float(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); t0=time.process_time(); nf=len(sys.argv)-3
    for a,fn in enumerate(sys.argv[3:]):
        d=json.load(open(fn)); m,N=d['m'],d['N']; z=np.array(d['z'],float); s0=z.sum(); q=np.r_[np.array(d['p'],float).ravel(),z]/s0; lab,sig=d['labels'],d['sigma']; t=len(lab); P=Prob(m,N); P.best(np.zeros(P.nq)); tl=t0+cpu*(a+1)/nf
        for k in range(N):
            for x in range(1,P.n-1): P.h2.addRow(-np.inf,0.,2,np.array([k*P.n+x,k*P.n+P.n-1],np.int32),np.array([1.,-1.]))
        best=(t,)
        while time.process_time()<tl:
            cap=[1. if w else 0. for w in d['w']]; Q=q; 
            for j in rng.permutation(t):
                if cap[j]==0 or time.process_time()>tl: continue
                old=cap[j]; ok=False; c2=list(cap); c2[j]=0.; v,q2,r=climb(P,lab,sig,Q,c2,4,tl)
                if v>1e-6: cap,Q=c2,q2
            k=sum(x>0 for x in cap)
            if k<best[0]: best=(k,Q,[(format(l,f'0{m}b'),''.join(map(str,s))) for l,s,x in zip(lab,sig,cap) if x>0]); np.save(f'drop_{N}_{k}.npy',Q); json.dump(dict(m=m,N=N,q=Q.tolist(),lab=lab,sig=sig,cap=cap),open(f'drop_{N}_{k}.json','w'))
        print('RESULT drop',fn,'m',m,'N',N,'start t',sum(w>0 for w in d['w']),'best t',best[0],best[2] if len(best)>1 else '',round(time.process_time()-t0,1),flush=True)
