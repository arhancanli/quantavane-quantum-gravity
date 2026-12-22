"""Smallest wedges allowed by Theorem B: interior graph I with two loops, unit inner edges, balanced boundary (branch node: field 2, boundary 1; other: 1,1).
Each node x hangs on a 4-leg-type hub: one unit leg to x, unit legs to a set J(x) of terminals (|J|=1: a direct edge). Search J with every inner edge blocked."""
import sys,itertools,time,random; import numpy as np
def theta(p):                                          # three paths between two branch nodes; lengths p (edges); sides alternate
    side=[0, sum(p[:1])%2]; E=[]; assert len({x%2 for x in p})==1
    for L in p:
        prev=0
        for k in range(1,L): side.append(k%2); E.append((prev,len(side)-1)); prev=len(side)-1
        E.append((prev,1))
    return side,E
def eight(p,q,s0=0):                                   # two even cycles sharing a node
    side=[s0]; E=[]
    for L in (p,q):
        prev=0
        for k in range(1,L): side.append((s0+k)%2); E.append((prev,len(side)-1)); prev=len(side)-1
        E.append((prev,0))
    return side,E
def dumb(p,q,d):                                       # two even cycles joined by a path with d edges
    side=[0]; E=[]; prev=0
    for k in range(1,d+1): side.append(k%2); E.append((prev,len(side)-1)); prev=len(side)-1
    for root,L in ((0,p),(prev,q)):
        pr=root
        for k in range(1,L): side.append((side[root]+k)%2); E.append((pr,len(side)-1)); pr=len(side)-1
        E.append((pr,root))
    return side,E
class Wedge:
    def __init__(s,side,E,t):
        s.side,s.E,s.t=side,[tuple(e) if side[e[0]]==0 else (e[1],e[0]) for e in E],t; n=len(side); s.n=n; d=np.zeros(n,int)
        for x,y in E: d[x]+=1; d[y]+=1
        s.d=d; s.f=d-1                                  # field to A (side 0) or B (side 1); boundary weight 1 each
        a=np.arange(1<<n); s.Z=((a[:,None]>>np.arange(n))&1).astype(np.int16)
        e0=np.zeros(1<<n,np.int16)
        for x,y in s.E: e0+=s.Z[:,x]!=s.Z[:,y]
        for x in range(n): e0+=s.f[x]*((1-s.Z[:,x]) if side[x]==0 else s.Z[:,x]); 
        s.e0=e0; X=np.arange(1<<t); s.cnt=np.array([[bin(int(j)&int(x)).count('1') for x in X] for j in range(1<<t)])
        s.sz=s.cnt[:,-1]; s.rev=np.stack([(s.Z[:,x]==0)&(s.Z[:,y]==1) for x,y in s.E],1)
        # hub cost when node value is v: min(k,size+1-k), k=v+|X&J|
        s.h=np.array([[[min(v+s.cnt[j,x],s.sz[j]+1-v-s.cnt[j,x]) for v in (0,1)] for x in X] for j in range(1<<t)],np.int16)
    def energy(s,J):
        H=s.h[list(J)]                                  # n x 2^t x 2
        base=H[:,:,0].sum(0); dl=(H[:,:,1]-H[:,:,0]).astype(np.int16); return s.e0[:,None]+s.Z@dl+base[None,:]   # 2^n x 2^t
    def score(s,J):
        e=s.energy(J); mn=e.min(0); tight=e==mn; g2=int(mn[0]+mn[-1]-s.n); bl=(s.rev.T.astype(np.int32)@tight.astype(np.int32)).sum(1)>0
        return int((~bl).sum()),g2,bl
def search(w,secs,seed=0,sizes=None):
    rg=random.Random(seed); t0=time.time(); hits={}; tried=0; best=99; full=[j for j in range(1,1<<w.t) if sizes is None or bin(j).count('1') in sizes]
    while time.time()-t0<secs:
        J=[rg.choice(full) for _ in range(w.n)]; s,g,_=w.score(J); s+=5*(g<=0); T=1.0; stale=0
        while stale<400 and time.time()-t0<secs:
            K=list(J); K[rg.randrange(w.n)]=rg.choice(full)
            if rg.random()<.3: K[rg.randrange(w.n)]=rg.choice(full)
            q,gg,_=w.score(K); q+=5*(gg<=0); tried+=1; stale+=1
            if q<s or rg.random()<np.exp(-(q-s)/.35): 
                if q<s: stale=0
                J,s=K,q
            best=min(best,s)
            if s==0:
                u=0
                for j in J: u|=j
                key=tuple(J); hits[key]=(w.score(J)[1],bin(u).count('1')); break
    return hits,tried,best
if __name__=='__main__':
    t=int(sys.argv[1]); secs=float(sys.argv[2]); sizes=(1,3) if len(sys.argv)<4 else tuple(int(c) for c in sys.argv[3])
    TOP={'theta222':theta((2,2,2)),'theta224':theta((2,2,4)),'theta244':theta((2,4,4)),'theta133':theta((1,3,3)),'theta333':theta((3,3,3)),'theta135':theta((1,3,5)),'eight44':eight(4,4),'dumb441':dumb(4,4,1)}
    for name,(sd,E) in TOP.items():
        w=Wedge(sd,E,t); h,tr,b=search(w,secs,1,sizes); print(f't={t} {name:9s} nodes {w.n} edges {len(w.E)} tried {tr} hits {len(h)} fewest unblocked {b}',list(h.items())[:2],flush=True)
