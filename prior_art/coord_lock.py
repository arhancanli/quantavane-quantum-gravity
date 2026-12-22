"""Coordinator's check of the statement: if the negative regions contain no three pairwise crossing members, e is valid as soon as e >= 0 on all Bell
pairs. Random e of that kind on 6 parties, tested on random graphs in exact integers; control: Ju-Czech (14) minus its Bell parts, which has
nonnegative Bell values but crossing triples and must go negative on their graph."""
import random,itertools,sys; sys.path.insert(0,'hec6'); import numpy as np
from bellx import G7,build,cutmat,entropies
rg=random.Random(4)
def cross(X,Y,n): F=(1<<n)-1; return all((X&~Y&F,Y&~X&F,X&Y,F&~(X|Y)))
def cuts(n,k):
    W=np.zeros((n+k,n+k),np.int64)
    for u,v in itertools.combinations(range(n+k),2):
        if rg.random()<.45: W[u,v]=W[v,u]=rg.randint(1,4)
    a=np.arange(1<<(n+k)); B=((a[:,None]>>np.arange(n+k))&1); c=((B@W)*(1-B)).sum(1); S=np.full(1<<n,10**9); np.minimum.at(S,a&((1<<n)-1),c); return S
n=6; full=(1<<n)-1; Gs=[cuts(n,4) for _ in range(150)]; tested=bad=0; lo=10**9
while tested<400:
    N=[]
    for r in rg.sample(range(1,full),12):
        if (full^r) in N: continue
        if not any(cross(r,x,n) and cross(r,y,n) and cross(x,y,n) for x,y in itertools.combinations(N,2)): N.append(r)
    if not any(cross(x,y,n) for x,y in itertools.combinations(N,2)): continue
    q={r:-rg.randint(1,3) for r in N}; b=lambda i,j:sum(c for r,c in q.items() if (r>>i&1)!=(r>>j&1))
    while True:                                            # add random positive regions that help until every Bell value is >= 0
        D=[(i,j) for i,j in itertools.combinations(range(n),2) if b(i,j)<0]
        if not D: break
        i,j=rg.choice(D); r=rg.choice([r for r in range(1,full) if (r>>i&1)!=(r>>j&1) and r not in N and (full^r) not in N]); q[r]=q.get(r,0)+1
    tested+=1; v=min(sum(c*int(S[r]) for r,c in q.items()) for S in Gs); lo=min(lo,v); bad+=v<0
print('random e with no crossing triple of negatives and all Bell values >= 0:',tested,'| negative on some graph:',bad,'| lowest value',lo)
P='ABCDEFGO'; e={'ACDE':5,'BCDF':4,'BCEG':4,'ACFG':5,'B':-4,'ADE':-2,'ACEF':-3,'BCDEF':-2,'ACDG':-1,'AFG':-2,'BCEFG':-2}; m=lambda s:sum(1<<P.index(c) for c in s); q={m(k):v for k,v in e.items()}
nn,W=build(7,*G7,dict(zip(P,range(8)))); S,_=entropies(7,nn,W,cutmat(7,nn)); s=lambda r:int(round(S[r])) if not r>>7&1 else int(round(S[255^r]))
for i,j in itertools.combinations(range(8),2):
    b=sum(c for r,c in list(q.items()) if (r>>i&1)!=(r>>j&1))
    if b:
        for r,c in ((1<<i,-b/2),(1<<j,-b/2),(1<<i|1<<j,b/2)): r=min(r,255^r); q[r]=q.get(r,0)+c
print('control (14) minus all Bell parts: Bell values now',{sum(c for r,c in q.items() if (r>>i&1)!=(r>>j&1)) for i,j in itertools.combinations(range(8),2)},'value on the Ju-Czech graph',sum(c*s(r) for r,c in q.items()),'(must be negative)')
