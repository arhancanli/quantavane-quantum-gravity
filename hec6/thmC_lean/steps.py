"""Exact test (Fractions) of every step used in lean/QGCFun.lean and QGCLocal.lean, on random dual data NOT made of chains.
Cube = bitmasks, A = full, B = 0. env = least f >= a with f and tau-f increasing (relaxation until stable)."""
import random
from fractions import Fraction as Q
def env(m,tau,a):
    f=list(a); ch=True
    while ch:
        ch=False
        for x in range(1<<m):
            for i in range(m):
                if not x>>i&1:
                    u=x|1<<i; d=tau[u]-tau[x]; assert d>=0
                    if f[u]<f[x]: f[u]=f[x]; ch=True
                    if f[x]<f[u]-d: f[x]=f[u]-d; ch=True
    return f
def run(m,rg):
    n=1<<m; F=n-1; V=range(n)
    rows=[[({x for x in V if x!=0 and (x==F or rg.random()<.5)},Q(rg.randint(1,6),rg.randint(1,3))) for _ in range(rg.randint(1,4))] for k in (0,1)]
    P=[[sum((y for U,y in r if x in U),Q(0)) for x in V] for r in rows]; b=[P[k][F] for k in (0,1)]
    # smallest-ish z with Sum y |ind-ind| <= d_z on every pair: edges are enough
    z=[max(sum(y*((x in U)!=((x|1<<i) in U)) for r in rows for U,y in r) for x in V if not x>>i&1)+rg.choice([0,0,1]) for i in range(m)]
    zz=[sum((z[i] for i in range(m) if x>>i&1),Q(0)) for x in V]; bad=[]
    if zz[F]<b[0]+b[1]: bad.append('beta')
    for x in V:
        for y in V:
            if abs(P[0][x]-P[0][y])+abs(P[1][x]-P[1][y])>zz[x]+zz[y]-2*zz[x&y]: bad.append('H')
            if P[0][x]+P[1][y]>zz[x|y]: bad.append('K')
    def add(P):
        f1=env(m,zz,P[0]); f2=env(m,[zz[x]-f1[x] for x in V],P[1]); 
        if f1!=[max(P[0][y] for y in V if y&x==y) for x in V]: bad.append('f1 formula')
        if any(f1[y]+P[1][y]>zz[y] for y in V) or f1[0] or f2[0] or f1[F]!=b[0] or f2[F]!=b[1]: bad.append('add_only')
        return f1,f2
    f=add(P); h=add([[b[k]-P[k][F^x] for x in V] for k in (0,1)]); g=[[b[k]-h[k][F^x] for x in V] for k in (0,1)]
    s=[[(f[k][x]+g[k][x])/2 for x in V] for k in (0,1)]; t=[zz[x]-s[0][x]-s[1][x] for x in V]; e=[sum(abs(s[k][x]-P[k][x]) for k in (0,1)) for x in V]; beta=zz[F]-b[0]-b[1]
    if any(e[x]>t[x] or t[x]+e[x]>beta for x in V): bad.append('step3')
    p=env(m,t,[(t[x]+e[x])/2 for x in V]); q=[t[x]-p[x] for x in V]
    if p[0] or q[0] or p[F]!=beta/2 or q[F]!=beta/2 or any(p[x]-q[x]<e[x] for x in V): bad.append('G')
    for x in V:
        for y in V:
            if sum(abs(a[x]-a[y]) for a in (*s,p,q))>zz[x]+zz[y]-2*zz[x&y]: bad.append('four-variation')
    rev=any(P[k][x]>P[k][x|1<<i] for k in (0,1) for x in V for i in range(m)); return bad,rev,any(e)
rg=random.Random(11); R=[run(m,rg) for m in (1,2,3,3,4) for _ in range(150)]
print('data sets',len(R),'with a reverse pair',sum(r[1] for r in R),'with a nonzero repair',sum(r[2] for r in R),'| violations',sorted({b for r in R for b in r[0]}))
