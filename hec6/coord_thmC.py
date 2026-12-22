"""Coordinator's check of Theorem C (QG1_LANE2.md 2C): build psi_1, psi_2, p, q exactly as written from random dual data, exact rationals;
check monotone, end values, sum = z, (G); then the final mass count with the blocks (p for B, q for A) and, as control, as printed."""
import random,sys; from fractions import Fraction as Q
def run(m,rg):
    n=1<<m; full=n-1; V=range(n); up=[(x,x|1<<i,i) for x in V for i in range(m) if not x>>i&1]; one=Q(1)
    def chain():                                                   # random chain of sets U: A=full in, B=0 out; masses
        k=rg.randint(1,4); order=[x for x in V if x not in(0,full)]; rg.shuffle(order); cuts=sorted(rg.sample(range(len(order)+1),min(k,len(order)+1)),reverse=True); return [(set(order[:c])|{full},Q(rg.randint(1,6))) for c in cuts]
    C=[chain(),chain()]; b=[sum(y for _,y in c) for c in C]; P=[[sum((y for U,y in c if x in U),Q(0)) for x in V] for c in C]
    z=[max(sum(abs(p[x]-p[u]) for p in P) for x,u,i in up if i==j)+rg.choice([0,0,1]) for j in range(m)]; Z=[sum(z[i] for i in range(m) if x>>i&1) for x in V]; beta=Z[full]-sum(b)
    if beta<0: return 'neg'
    def push(L,t):                                                 # max over y and cube paths y->x of L(y) - decreases of t
        v=list(L)
        for _ in range(4*m+4):
            ch=False
            for x,u,i in up:
                d=t[u]-t[x]; assert d>=0
                if v[x]>v[u]: v[u]=v[x]; ch=True
                if v[u]-d>v[x]: v[x]=v[u]-d; ch=True
            if not ch: return v
        return v
    def step1(P):
        f1=[max(P[0][y] for y in V if y&x==y) for x in V]; tau=[Z[x]-f1[x] for x in V]; return [f1,push(P[1],tau)]
    f=step1(P); h=step1([[b[k]-P[k][full^x] for x in V] for k in (0,1)]); g=[[b[k]-h[k][full^x] for x in V] for k in (0,1)]
    psi=[[(f[k][x]+g[k][x])/2 for x in V] for k in (0,1)]; t=[Z[x]-psi[0][x]-psi[1][x] for x in V]; e=[sum(abs(psi[k][x]-P[k][x]) for k in (0,1)) for x in V]
    p=push([(t[x]+e[x])/2 for x in V],t); q=[t[x]-p[x] for x in V]
    ok=all(F[u]>=F[x] for F in (*psi,p,q) for x,u,_ in up) and all(F[0]==0 for F in (*psi,p,q)) and psi[0][full]==b[0] and psi[1][full]==b[1] and p[full]==q[full]==beta/2 and all(p[x]-q[x]>=e[x] for x in V)
    inner=[x for x in V if x not in(0,full)]
    right=all((-(beta/2-p[x])-q[x]+beta/2)-e[x]>=0 for x in inner); printed=all((-p[x]-(beta/2-q[x])+beta/2)-e[x]>=0 for x in inner)
    rev=any(P[k][x]>P[k][u] for k in (0,1) for x,u,_ in up); return ok,right,printed,rev
rg=random.Random(7); R=[run(m,rg) for m in (2,3,3,4,4,5) for _ in range(250)]; R=[r for r in R if r!='neg']
print('data sets',len(R),'with a reverse pair',sum(r[3] for r in R),'| construction ok',sum(r[0] for r in R),'| final count ok (corrected)',sum(r[1] for r in R),'| ok as printed (control)',sum(r[2] for r in R))
