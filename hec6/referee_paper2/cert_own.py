"""Referee's own exact check of the certificate that S*-b_AB is not realisable, of the graph of S*, and of the counts 21/39. Integers only; own code."""
import json,re,itertools
from collections import deque
a='../../paper/anc/';C=json.load(open(a+'certificate_Sstar.json'));print({k:(type(v).__name__,(len(v) if hasattr(v,'__len__') else v),str(v)[:110]) for k,v in C.items()})
tex=open('../../paper/vector.tex').read();V=[int(x) for x in re.findall(r'\d+',tex)];assert len(V)==128 and V[0]==0
P='ABCDEFGO'
def S(R):                                     # from the printed vector; 2(S*-b)
    R=set(R)
    if 'O' in R:R=set(P)-R
    return 2*(V[sum(1<<P.index(p) for p in R)]-(('A' in R)!=('B' in R)))
q='ACDEFGO';sub=[frozenset(c) for k in range(1,8) for c in itertools.combinations(q,k)];ix={s:i for i,s in enumerate(sub)};n=127
s=[S(x) for x in sub]
sup=[[j for j in range(n) if sub[i]<sub[j]] for i in range(n)];dis=[[j for j in range(n) if not sub[i]&sub[j]] for i in range(n)]
sat=[]
for i in range(n):
    for j in range(i):
        if sub[i]<=sub[j] or sub[j]<=sub[i]:continue
        I=sub[i]&sub[j]
        if s[i]+s[j]==s[ix[sub[i]|sub[j]]]+(s[ix[I]] if I else 0):sat.append((i,j,ix[sub[i]|sub[j]]))
by=[[] for _ in range(n)]
for t in sat:
    for v in t:by[v].append(t)
subs=[[j for j in range(n) if sub[j]<sub[i]] for i in range(n)]
labels=[]
def assign(x,v,val):
    st=[(v,val)]
    while st:
        v,val=st.pop()
        if x[v]==val:continue
        if x[v]>=0:return False
        x[v]=val
        if val: st+=[(j,1) for j in sup[v]]+[(j,0) for j in dis[v]]
        else: st+=[(j,0) for j in subs[v]]
        for i,j,u in by[v]:
            if x[u]==0:pass
            if x[u]==1:
                if x[i]==0:st.append((j,1))
                if x[j]==0:st.append((i,1))
            if x[i]==0 and x[j]==0:st.append((u,0))
            if x[i]==1 or x[j]==1:st.append((u,1))
    return True
def dfs(x):
    v=next((i for i in range(n) if x[i]<0),None)
    if v is None:labels.append(tuple(x));return
    for val in (0,1):
        y=x[:]
        if assign(y,v,val):dfs(y)
dfs([-1]*n)
for x in labels:                              # full re-test of (L1)-(L3)
    assert all(not x[i] or all(x[j] for j in sup[i]) and not any(x[j] for j in dis[i]) for i in range(n)) and all(x[u]==(x[i]|x[j]) for i,j,u in sat)
print('Sat pairs',len(sat),'labels',len(labels))
own={x:k for k,x in enumerate(labels)}
def full(l):                                  # author's label: minimal regions
    l=[frozenset(r) for r in l];return tuple(int(any(r<=t for r in l)) for t in sub)
auth=[full(l) for l in C['labels']];assert set(auth)==set(labels) and len(auth)==len(labels)
aa=[0]*n
for r,c in (C['a'].items() if isinstance(C['a'],dict) else C['a']):
    if not isinstance(r,str):r,c=c,r
    aa[ix[frozenset(r)]]+=c
assert min(aa)>=0
party={p:auth.index(tuple(int(p in t) for t in sub)) for p in q};zero=auth.index((0,)*n)
rhs=sum(aa[i]*s[i] for i in range(n));lhs=0;mask=[0]*len(auth);bs=[]
for k,cu in enumerate(C['cuts']):
    J=cu['J'] if isinstance(cu,dict) and 'J' in cu else (cu.get('region') if isinstance(cu,dict) else cu[0]);b=(cu.get('b') if isinstance(cu,dict) else cu[1]);U=(cu.get('U') if isinstance(cu,dict) else cu[2])
    assert b>=0 and {p for p in q if party[p] in U}==set(J) and zero not in U
    lhs+=b*S(J);bs.append(b)
    for u in U:mask[u]|=1<<k
mt=None;bad=0;np_=0
for x,y in itertools.combinations(range(len(auth)),2):
    d=mask[x]^mask[y];l=sum(b for k,b in enumerate(bs) if d>>k&1);r=sum(aa[i] for i in range(n) if auth[x][i]!=auth[y][i]);bad+=l>r;np_+=1
print('pairs',np_,'violations',bad,'cuts',len(bs),'a>0:',sum(v>0 for v in aa),'LHS',lhs,'RHS',rhs,'certificate',bad==0 and lhs>rhs)
# graph of S*, own max flow
g=json.load(open(a+'graph_Sstar.json'));pv=g['party_vertex'];E=g['edges'];nv=1+max(max(e[:2]) for e in E)
def mf(src,snk):
    cap=[dict() for _ in range(nv+2)]
    for x,y,w in E:cap[x][y]=cap[x].get(y,0)+w;cap[y][x]=cap[y].get(x,0)+w
    for v,l in ((nv,src),(nv+1,snk)):
        for u in l:cap[v][u]=cap[u][v]=10**9
    f=0
    while 1:
        pr={nv:None};Q=deque([nv])
        while Q and nv+1 not in pr:
            u=Q.popleft()
            for w,c in cap[u].items():
                if c>0 and w not in pr:pr[w]=u;Q.append(w)
        if nv+1 not in pr:return f
        path=[];v=nv+1
        while pr[v] is not None:path.append((pr[v],v));v=pr[v]
        d=min(cap[u][v] for u,v in path);f+=d
        for u,v in path:cap[u][v]-=d;cap[v][u]+=d
pv=pv if isinstance(pv,dict) else dict(zip(P,pv))
ok=sum(mf([pv[p] for i,p in enumerate(P) if m>>i&1],[pv[p] for i,p in enumerate(P) if not m>>i&1])==V[m] for m in range(1,128))
print('graph of S*: vertices',nv,'edges',len(E),'regions equal to the printed vector',ok)
# 21 / 39
orb=set();orb2=set()
for L in itertools.combinations(range(16),5):
    X=[frozenset(i for i,l in enumerate(L) if l>>k&1) for k in range(4)]
    if any(x<=y for x,y in itertools.permutations(X,2)):continue
    im=lambda L,c:[tuple(sorted(sum(((l>>p[k]&1)^c)<<k for k in range(4)) for l in L)) for p in itertools.permutations(range(4))]
    orb.add(min(im(L,0)));orb2.add(min(im(L,0)+im(L,1)))
print('ways',len(orb),'with exchange of A and B',len(orb2))
