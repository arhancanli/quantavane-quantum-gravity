# Controls from the two graphs PRINTED in QG1_LANE4.md section 4 (data only). Own flow, own cut tables, exact integers.
import json,itertools,random,sys,numpy as np
from fractions import Fraction as Fr
from collections import deque
from scipy.optimize import linprog
def flow(n,E,src,snk):
    cap=[dict() for _ in range(n+2)]; s,t=n,n+1
    for a,b,x in E: cap[a][b]=cap[a].get(b,0)+x; cap[b][a]=cap[b].get(a,0)+x
    for v in src: cap[s][v]=10**9; cap[v].setdefault(s,0)
    for v in snk: cap[v][t]=10**9; cap[t].setdefault(v,0)
    f=0
    while 1:
        par={s:None}; q=deque([s])
        while q and t not in par:
            u=q.popleft()
            for v,c in cap[u].items():
                if c>0 and v not in par: par[v]=u; q.append(v)
        if t not in par: return f
        path=[];v=t
        while par[v] is not None: path.append((par[v],v)); v=par[v]
        d=min(cap[a][b] for a,b in path)
        for a,b in path: cap[a][b]-=d; cap[b][a]=cap[b].get(a,0)+d
        f+=d
def data(fn):
    d=json.load(open('../lane4/'+fn)); m=d['m']; tl=[(x,s) for x,s,w in zip(d['labels'],d['sigma'],d['w']) if w]; assert all(w in(0,1) for w in d['w'])
    return m,d['z'],d['b'],d['p'],tl,d['edges']
def exact(fn):
    m,z,b,p,tl,E=data(fn); N=len(b); top=(1<<m)-1; T=len(tl); n=(1<<m)+T
    assert all(p[k][0]==0 and p[k][top]==b[k] for k in range(N))
    H=max(sum(abs(p[k][x]-p[k][x^(1<<i)]) for k in range(N))-z[i] for x in range(1<<m) for i in range(m)); assert H<=0     # (H): e is valid
    dt=[sum(abs(p[k][x]-s[k]*b[k]) for k in range(N)) for x,s in tl]
    G=[tuple(e) for e in E]+[((1<<m)+j,x,1) for j,(x,s) in enumerate(tl)]
    A,B=top,0; ter=[(1<<m)+j for j in range(T)]; al=[A,B]+ter
    def S(R): return flow(n,G,R,[v for v in al if v not in R])
    X=[[ter[j] for j in range(T) if tl[j][0]>>i&1] for i in range(m)]; Z=[[ter[j] for j in range(T) if tl[j][1][k]] for k in range(N)]
    val=sum(z[i]*S([A]+X[i]) for i in range(m))+sum(dt[j]*S([ter[j]]) for j in range(T))-sum(b[k]*S([A]+Z[k]) for k in range(N))
    I=S([A])+S([B])-S([A,B]); beta=sum(z)-sum(b)
    inc=all(set(Z[i])-set(Z[j]) and set(Z[j])-set(Z[i]) for i in range(N) for j in range(i))
    print(fn,'t',T,'N',N,'(H) holds; e(S)',val,'I(A:B)',I,'beta',beta,'pairwise incomparable',inc,'=> any S_d has e <=',val,'- d*',Fr(I*beta,2),'< 0 : every step, however small, impossible')
    return val==0 and I>0 and beta>0
assert exact('cert_4_333_0.json') and exact('cert_3_355_0.json')
# subfamilies on the 4-cube graph: labels 0..15, A=15, B=0
m,z,b,p,tl,E=data('cert_4_333_0.json'); T=len(tl); prs=list(itertools.combinations(range(16),2)); ix={q:k for k,q in enumerate(prs)}
Us=np.array([u for u in range(1<<16) if u>>15&1 and not u&1]); bits=((Us[:,None]>>np.arange(16))&1).astype(bool)      # 2^14 patterns, A in, B out
C=np.stack([bits[:,a]^bits[:,c] for a,c in prs],1).astype(np.int64)
Us0=np.arange(1<<14)*2; b0=((Us0[:,None]>>np.arange(16))&1).astype(bool); C0=np.stack([b0[:,a]^b0[:,c] for a,c in prs],1).astype(np.int64)      # A,B out
c=np.zeros(len(prs),dtype=np.int64)
for a,q,x in E: c[ix[min(a,q),max(a,q)]]+=x
TL=np.array([x for x,s in tl])
def pend(bt,Z): return sum((bt[:,TL[j]]!=bool(Z>>j&1)).astype(np.int64) for j in range(T))
PS={Z:pend(bits,Z) for Z in range(1<<T)}; PN={Y:pend(b0,Y) for Y in range(1<<T)}
def Ssep(w,Z,D=1): return int((C@w+D*PS[Z]).min())
def Snon(w,D=1): v=C0@w; return [int((v+D*PN[Y]).min()) for Y in range(1<<T)]
full=(1<<T)-1; Zs=[sum(1<<j for j in range(T) if tl[j][1][k]) for k in range(4)]; Xs=[sum(1<<j for j in range(T) if tl[j][0]>>i&1) for i in range(4)]
S0={Z:Ssep(c,Z) for Z in range(1<<T)}; N0=Snon(c); g=(S0[0]+S0[full]-N0[full]); assert g%2==0; g//=2
def lp(P,F):
    A=[];bb=[]
    for X in P:
        i=Xs.index(X); r=np.array([((a^q)>>i)&1 for a,q in prs]); A.append(r); bb.append(int(r@c)-g)
        assert int(r@c)+sum(1 for x,s in tl if (x>>i&1)!=(X>>tl.index((x,s))&1))==S0[X]
    if 0 in P or full in P: raise SystemExit
    seen=set()
    for it in range(400):
        if it==0: v=np.zeros(len(prs))
        else:
            o=linprog(np.ones(len(prs)),A_ub=np.array(A,dtype=float),b_ub=np.array(bb,dtype=float),bounds=(0,None),method='highs')
            if o.status==2: return None
            v=o.x
        cv=C@v; new=0
        for Z in F:
            q=cv+PS[Z]; 
            for k in np.argsort(q)[:12]:
                if q[k]<S0[Z]-g-1e-7 and (Z,int(k)) not in seen: seen.add((Z,int(k))); A.append(-C[k]); bb.append(-(S0[Z]-g-int(PS[Z][k]))); new+=1
        if not new: break
    for D in (1,2,3,4,6,12,24,60,120,840):
        w=np.rint(v*D).astype(np.int64)
        if all(Ssep(w,Z,D)>=D*(S0[Z]-g) for Z in F) and all(Ssep(w,X,D)<=D*(S0[X]-g) for X in P): return D,w
    return 'round'
def step(F,D,w):
    q=1000; wd=(q-1)*D*c+w; QD=q*D; Y=Snon(wd,QD)          # d = 1/1000
    return all(Y[y]==QD*N0[y] for y in range(1<<T)), all(Ssep(wd,X,QD)*q<=q*QD*S0[X]-QD*g for X in Xs) and all(Ssep(wd,Z,QD)*q>=q*QD*S0[Z]-QD*g for Z in F), all(a==D*b_ for a,b_ in zip(Snon(w,D),N0))
print('g',g,'pairs of the four incomparable negatives, with the empty set and T:')
for r in (2,3,4):
    out=[]
    for sub in itertools.combinations(Zs,r):
        F=list(sub)+[0,full]; s=lp(Xs,F); out.append('infeasible' if s is None else s if isinstance(s,str) else ('solvable','step ok' if all(step(F,*s)[:2]) else 'STEP FAILS','d=1 keeps Y' if step(F,*s)[2] else 'd=1 breaks Y'))
    print(r,'negatives:',out)
# is adding the empty set and T to F free on a given graph?  (floating LP; numerical)
R=random.Random(3); ess=0; tot=0; ex=None
for _ in range(int(sys.argv[1])):
    F=[y for y in dict.fromkeys([R.randrange(1,full) for _ in range(9)]+R.sample(Zs,3))]+[0,full]
    if lp(Xs,F) is not None: continue
    tot+=1; cur=F[:]
    for Z in F:
        G=[y for y in cur if y!=Z]
        if G and lp(Xs,G) is None: cur=G
    if 0 in cur or full in cur: ess+=1; ex=ex or cur
print('RESULT random F infeasible',tot,'minimal infeasible family contains the empty set or T:',ess,ex)
