import sys,time; import numpy as np; from seesaw import Prob; from ratio import extract,worst; from tight import regions,tighten
from bellx import *; from ratio_ctrl import to_cube,cube_weights
from multiprocessing import Pool
pc=lambda x:bin(x).count('1')
def draw(p,rng):
    K=1<<p.m; c=np.zeros(p.M)
    for e,(a,b,i) in enumerate(p.E):
        if a>=K:                                             # inside K: A=1111, triples, pairs, singles, B=0000
            x,y=b-K,a-K; lv=pc(x)                            # x has one more bit than y
            c[e]={4:rng.integers(0,3),3:rng.integers(0,3) if rng.random()<.85 else 0,2:rng.integers(0,2),1:rng.integers(0,2)}[lv]
        elif i==p.m: c[e]=(rng.random()<{0:0,1:.15,2:.85,3:.85,4:0}[pc(a)])*rng.integers(1,3 if rng.random()<.2 else 2)
        else: c[e]=(rng.random()<.5)*rng.integers(1,3)
    # a pair vertex needs a route to B: join pairs to B through random singles
    ix={(a,b):i for i,(a,b,_) in enumerate(p.E)}
    for x in range(K):
        if pc(x)==2:
            s=rng.choice([1<<i for i in range(p.m) if x>>i&1]); c[ix[(K|x^int(s),K|x)]]+=1; c[ix[(K,K|x^int(s))]]+=1
    return c.astype(float)
def job(a):
    name,labels,seed,sec=a; p=Prob(labels); rng=np.random.default_rng(seed); R=regions(p); t=time.time(); n=ts=hit=0; low=9; ex=None
    while time.time()-t<sec:
        n+=1; c=draw(p,rng)
        for _ in range(2): c=tighten(p,c,rng,R)
        V,_=p.mincuts(c,[1,2]); g=(V[1]+V[2]-c[p.dir==p.m].sum())/2
        if g<=1e-6: continue
        r=extract(p,c); ts+=1; rho=float(r[0])
        if rho<low: low=rho; ex=c.tolist()
        hit+=rho<1-2e-3
    return name,labels,n,ts,hit,low,ex
if __name__=='__main__':
    nm=dict(zip('ABCDEFGO',range(8))); lab=lambda P,*X:[sum(1<<i for i,x in enumerate(X) if q in x) for q in P]
    k6=lab('CDEFGO','CDE','EGO','DFO','CFG'); s=float(sys.argv[2]); sd=int(sys.argv[1])
    with Pool(2) as P:
        for r in P.imap(job,[('t=6 K4 (must hit)',k6,sd,s),('t=6 K4 (must hit)',k6,sd+1,s)]): print(r[0],'drawn',r[2],'tested',r[3],'hits',r[4],'lowest rho',round(r[5],4),flush=True)
