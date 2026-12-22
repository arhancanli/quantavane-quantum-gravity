"""Exact test (Fractions) of every step planned for lean/QGLFun.lean + QGLLocal.lean (Theorem L: one chain, any number of regions without A).
P from random rows U (A in, B out), n from random rows V (A, B out); (H) for all rows together. Control: the same formulas with TWO grouped functions P1, P2 and n."""
import random
from fractions import Fraction as Q
def env(m,tau,a):
    f=list(a); ch=True
    while ch:
        ch=False
        for x in range(1<<m):
            for i in range(m):
                if not x>>i&1:
                    u=x|1<<i; d=tau[u]-tau[x]
                    if d<0: raise ValueError
                    if f[u]<f[x]: f[u]=f[x]; ch=True
                    if f[x]<f[u]-d: f[x]=f[u]-d; ch=True
    return f
def run(m,rg,groups):
    n_=1<<m; F=n_-1; V=range(n_); inner=[x for x in V if x not in (0,F)]
    rU=[[({x for x in inner if rg.random()<.5}|{F},Q(rg.randint(1,6),rg.randint(1,3))) for _ in range(rg.randint(1,3))] for _ in range(groups)]
    rV=[({x for x in inner if rg.random()<.3},Q(rg.randint(1,6),rg.randint(1,3))) for _ in range(rg.randint(0,3))]
    allr=[r for g in rU for r in g]+rV
    P=[[sum((y for U,y in g if x in U),Q(0)) for x in V] for g in rU]; n=[sum((y for U,y in rV if x in U),Q(0)) for x in V]; b=[p[F] for p in P]
    z=[max(sum(y*((x in U)!=((x|1<<i) in U)) for U,y in allr) for x in V if not x>>i&1) for i in range(m)]
    zz=[sum((z[i] for i in range(m) if x>>i&1),Q(0)) for x in V]; bad=set(); beta=zz[F]-sum(b)
    if beta<0: bad.add('beta')
    def hull(P):
        out=[]; tau=zz
        for p in P: f=env(m,tau,p); out.append(f); tau=[t-g for t,g in zip(tau,f)]
        return out,tau
    if groups==1:
        if any(P[0][y]+n[x]>zz[x|y] for x in V for y in V): bad.add('K')
    try:
        f,tf=hull(P); h,th=hull([[b[k]-P[k][F^x] for x in V] for k in range(groups)])
        if any(tf[x]<n[x] for x in V) or any(th[x]<n[F^x] for x in V): bad.add('room for n')
        g=[[b[k]-h[k][F^x] for x in V] for k in range(groups)]; s=[[(f[k][x]+g[k][x])/2 for x in V] for k in range(groups)]
        t=[zz[x]-sum(u[x] for u in s) for x in V]; e=[sum(abs(s[k][x]-P[k][x]) for k in range(groups))+n[x] for x in V]
        if any(e[x]>t[x] or t[x]+e[x]>beta for x in V): bad.add('step3')
        p=env(m,t,[(t[x]+e[x])/2 for x in V]); q=[t[x]-p[x] for x in V]
        if p[0] or q[0] or p[F]!=beta/2 or q[F]!=beta/2 or any(p[x]-q[x]<e[x] for x in V): bad.add('G')
        if any(sum(abs(a[x]-a[y]) for a in (*s,p,q))>zz[x]+zz[y]-2*zz[x&y] for x in V for y in V): bad.add('four-variation')
        if any(s[k][0] or s[k][F]!=b[k] for k in range(groups)): bad.add('ends')
    except ValueError: bad.add('not monotone')
    return bad,any(n),any(P[k][x]>P[k][x|1<<i] for k in range(groups) for x in V for i in range(m))
for groups in (1,2):
    rg=random.Random(17); R=[run(m,rg,groups) for m in (2,3,3,4) for _ in range(400)]
    print('groups',groups,'data',len(R),'with n>0',sum(r[1] for r in R),'with a reverse pair',sum(r[2] for r in R),'| data sets with a violation',sum(bool(r[0]) for r in R),sorted({b for r in R for b in r[0]}))
