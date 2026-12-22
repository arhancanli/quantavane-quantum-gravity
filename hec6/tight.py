"""Random tight starts: draw a graph on the cube, contract it to its own min cuts for AX_i and AB, then measure rho (<= 1; < 1 = counterexample)."""
import sys,time; import numpy as np; from seesaw import Prob; from ratio import extract,worst
def regions(p):
    out=[]
    for i in range(p.m+1):
        mem=[j for j,v in enumerate(p.term) if v>>i&1]; fl=p.N in mem
        if fl: mem=[j for j in range(p.N+1) if j not in mem]
        out.append((sum(1<<j for j in mem),fl))
    return out
def tighten(p,c,rng,R):
    regs=sorted({r for r,_ in R}); V,C=p.mincuts(c,regs); w=rng.integers(2); lab=np.zeros(p.n,int)
    for i,(r,fl) in enumerate(R): z=C[r][w]; z=~z if fl else z; lab|=(z.astype(int)<<i)
    ix=p.__dict__.setdefault('ix',{(a,b):i for i,(a,b,_) in enumerate(p.E)}); d=np.zeros(p.M)
    for e in np.nonzero(c)[0]:
        x,y=int(lab[p.Ei[e]]),int(lab[p.Ej[e]])
        for i in rng.permutation(p.m+1):
            if (x^y)>>i&1: z=x^(1<<int(i)); d[ix[(min(x,z),max(x,z))]]+=c[e]; x=z
    return d
def draw(p,rng):
    K=1<<p.m; c=np.zeros(p.M); mode=rng.integers(3)
    ins=(p.Ei>=K)&(p.Ej>=K); out=(p.Ei<K)&(p.Ej<K); bd=p.dir==p.m; W=rng.random(p.M)
    c[ins]=(rng.integers(1,4,ins.sum()))*(W[ins]<rng.choice([.5,.7,.9])); c[out]=rng.integers(1,3,out.sum())*(W[out]<rng.choice([.3,.6,1])); c[bd]=(rng.integers(1,2 if mode else 3,bd.sum()))*(W[bd]<rng.choice([.4,.7,1])); return c.astype(float)
def sample(p,rng,R):
    c=draw(p,rng)
    for _ in range(2): c=tighten(p,c,rng,R)
    V,_=p.mincuts(c,[1,2]); g=(V[1]+V[2]-c[p.dir==p.m].sum())/2
    return (c,g) if g>1e-6 else (None,0)
def search(p,rng,sec,steps=2):
    R=regions(p); t=time.time(); n=tested=0; best=(9,None); hits=0
    while time.time()-t<sec:
        n+=1; c,g=sample(p,rng,R)
        if c is None: continue
        for k in range(steps):
            r=extract(p,c)
            if r is None: break
            tested+=1; rho=float(r[0])
            if rho<best[0]: best=(rho,c.copy())
            if rho<1-2e-3: hits+=1; break
            if k+1<steps: _,c=worst(p,r[1],r[2]); c=tighten(p,c+0.02*c.max()*rng.random(p.M)*(rng.random(p.M)<.3),rng,R)
    return n,tested,hits,best
if __name__=='__main__':
    lab=lambda P,*X:[sum(1<<i for i,x in enumerate(X) if q in x) for q in P]; rng=np.random.default_rng(int(sys.argv[1]))
    for name,l in (('t=6 K4 pattern (must hit)',lab('CDEFGO','CDE','EGO','DFO','CFG')),('t=5, K4 minus one terminal',lab('CDEFG','CDE','EG','DF','CFG'))):
        n,t,h,b=search(Prob(l),rng,float(sys.argv[2])); print(name,'draws',n,'tested',t,'rho<1 hits',h,'lowest rho',round(b[0],4),flush=True)
