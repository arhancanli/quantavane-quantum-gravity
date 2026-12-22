"""General contraction cube: any positive regions (index r < 2^n: AX, else 2^n+Y), sides never contain B; nested => implied, disjoint => not both."""
from pc import *
class GenCube(Cube):
    def __init__(s,n,R,cap=6000):
        s.n=n; s.P=list(R); m=len(R); s.m=m-1; F=1<<n; mem=[(1|(r<<1)) if r<F else (r-F)<<1 for r in R]     # bit0 = A, then terminals
        up=[sum(1<<j for j in range(m) if mem[i]&mem[j]==mem[i]) for i in range(m)]; no=[sum(1<<j for j in range(m) if not mem[i]&mem[j]) for i in range(m)]
        Ls={0}; fr=[0]
        while fr:
            nx=[]
            for l in fr:
                for i in range(m):
                    q=l|up[i]
                    if q not in Ls and not any(q>>j&1 and no[j]&q for j in range(m)): Ls.add(q); nx.append(q)
            if len(Ls)>cap: raise TooBig
            fr=nx
        nd=sorted(Ls); s.lab=nd; s.ix={l:i for i,l in enumerate(nd)}; s.nv=len(nd); E=[(i,s.ix[l|1<<d],d) for i,l in enumerate(nd) for d in range(m) if not l>>d&1 and l|1<<d in s.ix]
        s.eu,s.ev,s.dr=map(np.array,zip(*E)); s.M=len(E); lab=lambda b:sum(1<<i for i in range(m) if mem[i]>>b&1); s.tn=[s.ix[lab(0)],s.ix[0]]+[s.ix[lab(t+1)] for t in range(n)]
        s.mask=regmask(n); s.nr=2<<n; s.sep=(np.arange(s.nr)<F)*1.0; s.h=None; s.ie=s.it=None
def bellpart(q,n):                                        # q: {region: coef}; returns q - (e(b_AB)/2) I(A:B)
    F=1<<n; k=sum(c for r,c in q.items() if r<F)/2; q=dict(q)
    for r,c in ((0,-k),(F-1,-k),(2*F-1,k)): q[r]=q.get(r,0)+c
    return {r:c for r,c in q.items() if c}
def empty(q,n,v):                                         # terminal v emptied: S(Xv) = S(X)
    out={}; F=1<<n
    for r,c in q.items():
        a,x=(0,r) if r<F else (1,r-F); y=dropbit(x&~(1<<v),v)
        if a and y==0: continue
        k=(a<<(n-1))+y; out[k]=out.get(k,0)+c
    return {r:c for r,c in out.items() if c}
def valid(q,n,tend=None,cap=6000):                        # min of q over all graphs with total weight NORM
    R=[r for r,c in q.items() if c>0]; cb=GenCube(n,R,cap); zz=np.array([q[r] for r in R],float); bb=np.zeros(cb.nr)
    for r,c in q.items():
        if c<0: bb[r]=-c
    c=cb.worst(zz,bb,None,0,maxit=2000,tend=tend); return float(zz@np.array([c[cb.dr==i].sum() for i in range(len(R))])-bb@cb.S(c)[0]),cb,c
