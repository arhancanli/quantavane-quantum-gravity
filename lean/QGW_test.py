# Exact tests of the intermediate claims of LEAN_THMW.md (proof version with a pointer map p), small random networks.
import random, sys, itertools
from fractions import Fraction as F
seed=int(sys.argv[1]); n_ok=int(sys.argv[2]); rnd=random.Random(seed)
def comps(vs,adj):
    vs=set(vs); out=[]
    while vs:
        st=[vs.pop()]; c=set(st)
        while st:
            x=st.pop()
            for y in list(vs):
                if adj(x,y): vs.discard(y); c.add(y); st.append(y)
        out.append(c)
    return out
def pointer(vs,adj):
    """claim P: edges<=vertices in every component -> p with p x=y or p y=x on every edge (tree rooted at the extra edge)"""
    p={}
    for c in comps(vs,adj):
        E=[(x,y) for x in c for y in c if x<y and adj(x,y)]
        if len(E)>len(c): return None
        # spanning tree
        r=min(c); T=[]; seen={r}; q=[r]
        while q:
            x=q.pop()
            for y in c:
                if y not in seen and adj(x,y): seen.add(y); T.append((min(x,y),max(x,y))); q.append(y)
        ex=[e for e in E if e not in T]; assert len(ex)<=1
        a,b=ex[0] if ex else (r,r)
        p[a]=b; seen={a}; q=[a]
        while q:
            x=q.pop()
            for y in c:
                if y not in seen and (min(x,y),max(x,y)) in T: seen.add(y); p[y]=x; q.append(y)
        for x,y in E: assert p[x]==y or p[y]==x
    return p
def run():
    nt=rnd.randint(3,5); ni=rnd.randint(1,4); n=nt+ni; A,B=0,1; term=set(range(nt))
    w=[[0]*n for _ in range(n)]; dens=rnd.choice([.4,.6,.9]); mx=rnd.choice([1,2,4])
    for u in range(n):
        for v in range(u+1,n):
            if u<2 and v<2 and rnd.random()<.8: continue
            if rnd.random()<dens: w[u][v]=w[v][u]=rnd.randint(1,mx)
    full=(1<<n)-1; tm=(1<<nt)-1
    def cut(w,U): return sum(w[u][v] for u in range(n) if U>>u&1 for v in range(n) if not U>>v&1)
    def allS(w):
        cu=[cut(w,U) for U in range(1<<n)]; S={}
        for U in range(1<<n):
            X=U&tm; S[X]=min(S.get(X,cu[U]),cu[U])
        return cu,S
    cu,S=allS(w); g2=S[1]+S[2]-S[3]
    if g2<=0: return None
    Ks=[U for U in range(1<<n) if U&tm==3 and cu[U]==S[3]]
    K=rnd.choice(Ks); inK=lambda v:K>>v&1
    I=[v for v in range(n) if inK(v) and v not in(A,B)]
    p=pointer(I,lambda x,y:w[x][y]>0)
    tight=[U for U in range(1<<n) if U&1 and not U&2 and cu[U]==S[U&tm]]
    allowed=lambda x,y: inK(x) and inK(y) and w[x][y]>0 and not any(C>>y&1 and not C>>x&1 for C in tight)
    par={A:None}; q=[A]
    while q:
        x=q.pop()
        for y in range(n):
            if y not in par and allowed(x,y): par[y]=x; q.append(y)
    R=set(par)
    if p is None: return 'stuck2' if B not in R else 'free2'
    assert B in R,'CLAIM W fails'
    # claim L + table on an ARTIFICIAL R: R0 = any set with A in, B out, D-edges inside I; cuts tight when they exist, any family otherwise
    # claim d: delta from the walk, all cuts >=1, tight cuts =1, small extraction exact on every region, with K the smallest min cut in K
    K1=min((k for k in Ks if k&~K==0),key=lambda k:bin(k).count('1'))
    for M in range(1,1<<n):
        if M&~K1==0 and not M&3: assert cu[K1&~M]>cu[K1]
    al1=lambda x,y: K1>>x&1 and K1>>y&1 and allowed(x,y)
    par={A:None}; q=[A]
    while q:
        x=q.pop()
        for y in range(n):
            if y not in par and al1(x,y): par[y]=x; q.append(y)
    assert B in par
    de=[[0]*n for _ in range(n)]; y=B
    while par[y] is not None: x=par[y]; de[x][y]+=1; de[y][x]+=1; y=x
    dc=[cut(de,U) for U in range(1<<n)]
    for U in range(1<<n):
        if U&1 and not U&2: assert dc[U]>=1
    for C in tight: assert dc[C]==1
    cand=[F(w[u][v],de[u][v]) for u in range(n) for v in range(n) if de[u][v]]
    cand+=[F(cu[U]-S[U&tm],dc[U]) for U in range(1<<n) if dc[U] and cu[U]>S[U&tm]]
    cand+=[F(cu[U]-cu[K1],dc[U]) for U in range(1<<n) if dc[U] and cu[U]>cu[K1]]
    d=min(cand); w2=[[w[u][v]-d*de[u][v] for v in range(n)] for u in range(n)]
    _,S2=allS(w2)
    for X in S: assert S2[X]==S[X]-(d if (X&1)!=(X>>1&1) else 0)
    return 'ok'
def table():
    """pair table: states of u,v: outside K, or side R/notR, is A/B, membership of u,v in L u, L v; returns worst coefficient sum"""
    worst=-9;cnt=0
    # position: 'o' outside, 'A','B', 'r' (R minus A), 's' (K-R minus B)
    for pu,pv in itertools.product('oABrs',repeat=2):
        if pu==pv and pu in 'AB': continue
        for uu,uv,vu,vv,same in itertools.product([0,1],repeat=5):  # xy = [y in L x]
            if same and (uu!=vu or uv!=vv): continue   # L u = L v
            if pu=='A' and not vu or pv=='A' and not uv or pu=='B' and vu or pv=='B' and uv: continue
            if pu==pv and pu in 'rs' and not same: continue
            Rr='Ar'
            def blocked(px,py,xx,xy,yx,yy):  # x in R, y in K-R : x!=A, x not in Lx, y in Lx  or  y!=B, y in Ly, x not in Ly
                return (px!='A' and not xx and xy) or (py!='B' and yy and not yx)
            if pu in Rr and pv in 'Bs' and not blocked(pu,pv,uu,uv,vu,vv): continue
            if pv in Rr and pu in 'Bs' and not blocked(pv,pu,vv,vu,uv,uu): continue
            def cls(p,x): return {'o':'o','A':'P','B':'Q','r':'P' if x else 'M1','s':'M2' if x else 'Q'}[p]
            cu_,cv=cls(pu,uu),cls(pv,vv)
            def f(a,b,bLa):
                t=(a=='P')*(b!='P')+(a=='Q')*(b!='Q')-(a!='o')*(b=='o')
                if a=='M1': t+=(not bLa and not(b=='M1' and same))-(bLa)
                if a=='M2': t+=(bLa and not(b=='M2' and same))-(not bLa)
                return t
            s=f(cu_,cv,uv)+f(cv,cu_,vu); worst=max(worst,s); cnt+=1
    return worst,cnt
print('TABLE worst, states',table())
from collections import Counter
c=Counter()
while c['ok']<n_ok: c[run()]+=1
print('RESULT',dict(c))
