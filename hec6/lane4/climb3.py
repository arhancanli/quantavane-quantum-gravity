"""theta start (or random dual start 'R'), then seesaw with plateau re-weighting. usage m N cpu seed z1 mode steps"""
import numpy as np,sys,time; from theta import *
def rdual(P,rng):
    m,n,N=P.m,P.n,P.N; Z=N*n; g=np.zeros(P.nq); D=np.zeros((N,n)); lab=rng.permutation(np.arange(1,n-1))[:rng.integers(6,n-1)]
    prs=[(x,y) for x in lab for y in lab if x!=y and x&y==x]
    if len(prs)<5: return g
    for j in rng.permutation(len(prs))[:rng.integers(5,len(prs)+1)]:
        x,y=prs[j]; w=rng.integers(1,3)
        if rng.random()<.25: D[:,x]-=w; D[:,y]+=w; g[Z:]-=w*(P.sz[y]-P.sz[x]); g[[k*n+y for k in range(N)]]+=w; g[[k*n+x for k in range(N)]]-=w
        else: k=rng.integers(N); D[k,x]+=w; D[k,y]-=w; g[k*n+x]+=w; g[k*n+y]-=w
    # D>0 : psi_k(x) wants up by lambda... removal cost at x: (p-psi)^+ pays max D^+ /2 a'(x); adding pays max D^- /2 a(x)
    for x in lab:
        wm=max(D[:,x].max(),0)/2; wp=max((-D[:,x]).max(),0)/2
        g[Z:]-=wm*(1-P.sz[x]); g[[k*n+n-1 for k in range(N)]]+=wm; g[[k*n+x for k in range(N)]]-=wm
        g[Z:]-=wp*P.sz[x]; g[[k*n+x for k in range(N)]]+=wp
    return g
if __name__=='__main__':
    m,N,sec,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); P=Prob(m,N,np.ones(m) if sys.argv[5]=='1' else None); mode=sys.argv[6]; st=int(sys.argv[7])
    rng=np.random.default_rng(seed); t0=time.process_time(); n0=n1=n=0; b=(0,None)
    while time.process_time()-t0<sec:
        if mode=='T':
            r=randgraph(m,N,rng,[(3,3,3),(2,4,4)][rng.integers(2)])
            if r is None: continue
            g=obj(P,*r)
        else: g=rdual(P,rng)
        n+=1; q=P.best(g); v0=g@q; n0+=v0>1e-6; hit=v0>1e-6
        for _ in range(st):
            P.settheta(rng.exponential(size=P.nr-P.r0)+.05); v,y,_c=P.val(q)
            if v>1e-6: hit=True; b=max(b,(v,q),key=lambda t:t[0]); break
            g=P.B1.T@y; q=P.best(g/(np.abs(g).max()+1e-12)+.05*rng.normal(size=P.nq))
        n1+=hit
    print('RESULT climb3',sys.argv[1:],'starts',n,'direct hits',n0,'hits after climb',n1,'max',round(b[0],4),flush=True)
    if b[1] is not None: np.save(f'cl_{m}_{N}.npy',b[1])
