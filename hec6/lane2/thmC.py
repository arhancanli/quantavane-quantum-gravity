"""Check of the explicit construction in Theorem C: random data p=(p1,p2) on the m-cube with sum|dp_k|<=z_i; build f,g,psi,t,p,q; assert every property."""
import sys; import numpy as np; from twoneg import Pr
rng=np.random.default_rng(2)
def bf(low,tau,m):                      # max over y and paths y->x of low(y) - sum of decreases of tau
    f=low.copy(); V=1<<m
    for _ in range(4*m):
        o=f.copy()
        for i in range(m):
            for x in range(V):
                if not x>>i&1: y=x|1<<i; f[y]=max(f[y],f[x]); f[x]=max(f[x],f[y]-(tau[y]-tau[x]))
        if np.abs(f-o).max()<1e-13: break
    return f
def addonly(p,z,m):
    V=1<<m; M=p[0].copy()
    for i in range(m):
        for x in range(V):
            if x>>i&1: M[x]=max(M[x],M[x^(1<<i)])
    return np.array([M,bf(p[1],z-M,m)])
def mono(f,m): return min(f[x|1<<i]-f[x] for x in range(1<<m) for i in range(m) if not x>>i&1)
worst=0; n=0; rev=0
for m in (3,4,5):
    P=Pr(m,2); full=(1<<m)-1
    for i in range(1<<m): P.hH.changeColBounds(P.inn(i),0,0)
    for trial in range(400 if m<5 else 120):
        d=P.data(rng.normal(size=P.nd)*(rng.random(P.nd)<rng.choice([.1,.3,1]))); d2=P.data(rng.normal(size=P.nd)); d=d if rng.random()<.5 else .5*d+.5*d2
        z=np.array([sum(d[i] for i in range(m) if x>>i&1) for x in range(1<<m)]); p=np.array([[d[P.ip(k,x)] for x in range(1<<m)] for k in (0,1)]); b=p[:,full]; beta=z[full]-b.sum()
        rev+=min(mono(p[0],m),mono(p[1],m))<-1e-9
        f=addonly(p,z,m); inv=np.arange(full,-1,-1); g=b[:,None]-addonly(b[:,None]-p[:,inv],z[full]-z[inv] if 0 else z,m)[:,inv]
        psi=(f+g)/2; t=z-psi.sum(0); e=np.abs(psi-p).sum(0); q1=bf((t+e)/2,t,m); q2=t-q1
        v=max(-mono(psi[0],m),-mono(psi[1],m),-mono(t,m),-mono(q1,m),-mono(q2,m),np.abs(psi[:,0]).max(),np.abs(psi[:,full]-b).max(),abs(q1[0]),abs(q1[full]-beta/2),(e-(q1-q2)).max()); worst=max(worst,v); n+=1
print('RESULT data sets',n,'with a reverse pair',rev,'largest violation of any property',worst)
