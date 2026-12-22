"""(T) step with the LEAST p >= L (p, t-p increasing), exact integers. t increasing on the m-cube, t(0)=0, t(1)=beta (even); at condition labels up,down signed with
2up<=a, 2down<=beta-a, t=a-up+down, e=up+down (signed), L=max(0,(t+e)/2); L=beta/2 at top; L=0 elsewhere. Everything doubled to stay integral.
Checks: p>=L, p and q=t-p increasing, p(0)=0, p(1)=q(1)=beta/2, and p-q>=e at condition labels. Also counts how often the closed formula max_y L(y)-t(y)+t(x&y) breaks q."""
import random
random.seed(7); bad=0; closed=0; N=20000; neg=0; cond=0
for it in range(N):
    m=random.choice([3,4]); n=1<<m; t=[0]*n
    for x in range(1,n): t[x]=max(t[x&~(1<<i)] for i in range(m) if x>>i&1)+random.choice([0,0,1,2,3])
    t[n-1]+=t[n-1]&1; beta=t[n-1]
    T=[2*v for v in t]; B=2*beta; L=[0]*n; L[n-1]=beta; E={}
    for x in random.sample(range(1,n-1),random.randint(1,min(5,n-2))):
        # e any signed number with e<=t and t+e<=beta (this is exactly (T))
        e=random.randint(-3,min(t[x],beta-t[x])) if min(t[x],beta-t[x])>=-3 else None
        if e is None: continue
        E[x]=e; L[x]=max(0,t[x]+e); neg+=e<0; cond+=1        # doubled L
    p=L[:]; ch=True
    while ch:
        ch=False
        for x in range(n):
            for i in range(m):
                y=x^(1<<i); v=p[y]-(max(0,T[y]-T[x]))
                if v>p[x]: p[x]=v; ch=True
    inc=lambda f: all(f[x]<=f[x|1<<i] for x in range(n) for i in range(m) if not x>>i&1)
    q=[T[x]-p[x] for x in range(n)]
    ok=inc(p) and inc(q) and p[0]==0 and p[-1]==beta and q[-1]==beta and min(q)>=0 and all(p[x]-q[x]>=2*E[x] for x in E)
    bad+=not ok
    pc=[max(L[y]-T[y]+T[x&y] for y in range(n)) for x in range(n)]
    closed+=not(inc(pc) and inc([T[x]-pc[x] for x in range(n)]))
print('data',N,'condition labels',cond,'with e<0',neg,'| least function fails',bad,'| closed formula fails',closed)
