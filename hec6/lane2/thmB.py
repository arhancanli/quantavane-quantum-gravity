"""Brute-force check of Theorem B / B' (exact integers for entropies, LP for f). Random graphs, 5 other terminals + inner vertices.
K = smallest min cut of AB. phi(s)=S(A)+w(s)-F(s), 2f in core of phi and 2f <= psi_Z. Then rebuild G' and compare ALL entropies."""
import numpy as np, itertools, sys
from plat import newlp,inf
rng=np.random.default_rng(int(sys.argv[1])); T=5; done=tried=0; bad=0; two_ok=two_no=0; nontriv=0
def allS(n,W,t):               # t terminals first; returns S[mask], and min over inner
    k=n-t; X=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64); cost=((X@W)*(1-X)).sum(1); return cost.reshape(1<<k,1<<t),X
while done<int(sys.argv[2]):
    n=2+T+4; tried+=1; W=np.zeros((n,n),int); p=rng.choice([.3,.45,.6])
    for i in range(n):
        for j in range(i+1,n):
            if rng.random()<p*(1.6 if j>=7 else .5): W[i,j]=W[j,i]=rng.integers(1,5)
    C,X=allS(n,W,2+T); S=C.min(0); g2=S[1]+S[2]-S[3]
    if g2<=0: continue
    full=(1<<(2+T))-1; inner=[i for i in range(4) if all(C[a,3]>S[3] or a>>i&1 for a in range(16))]        # in every min cut of AB
    K=[0,1]+[7+i for i in inner]; O=[v for v in range(n) if v not in K]; ed=[(u,v,W[u,v]) for u in K for v in O if W[u,v]]
    if len(ed)>10 or len(inner)<2: continue
    m=len(ed); w=np.array([e[2] for e in ed]); assert w.sum()==S[3]
    # F(s): inner split
    F=np.full(1<<m,10**9); sm=(np.arange(1<<m)[:,None]>>np.arange(m))&1
    for a in range(1<<len(inner)):
        U={0}|{7+inner[i] for i in range(len(inner)) if a>>i&1}; ci=sum(W[u,v] for u in U for v in K if v not in U); inn=np.array([e[0] in U for e in ed])*1; F=np.minimum(F,ci+(np.abs(sm-inn)*w).sum(1))
    # outer(s,Z)
    Ot=[v for v in O if v<7]; Oi=[v for v in O if v>=7]
    def outer(Z):
        out=np.full(1<<m,10**9)
        for a in range(1<<len(Oi)):
            side={v:(Z>>v&1) for v in Ot}; side.update({v:(a>>i&1) for i,v in enumerate(Oi)}); co=sum(W[u,v] for u in O for v in O if u<v and side[u]!=side[v]); os_=np.array([side[e[1]] for e in ed]); ok=(sm==os_).all(1); out[ok]=np.minimum(out[ok],co)
        return out
    phi=S[1]+sm@w-F; g=g2/2
    assert phi[0]==0 and phi[-1]==2*S[1]-g2
    def solve(Zs):
        h=newlp(); [h.addVar(0,inf) for _ in range(m)]
        for i in range(m): h.changeColCost(i,float(rng.random()))
        for s in range(1,1<<m): k=np.nonzero(sm[s])[0].astype(np.int32); up=float(phi[-1]) if s==(1<<m)-1 else min([inf]+[float(S[1]+sm[s]@w+o[s]-S[Z]) for Z,o in Zs if o[s]<10**8]); h.addRow(float(phi[s]),up,len(k),k,np.ones(len(k)))
        h.run(); return np.array(h.getSolution().col_value)/2 if str(h.getModelStatus()).endswith('kOptimal') else None
    Zall=[Z for Z in range(4,full+1,4)]; Z=int(rng.choice(Zall))|1; f=solve([(Z,outer(Z))]); done+=1; nontriv+=len(inner)>=3
    if f is None: bad+=1; print('NO f for one Z',Z); continue
    keep=[0,1]+O; W2=W[np.ix_(keep,keep)].astype(float); W2[:2,:]=0; W2[:,:2]=0; pos={v:i for i,v in enumerate(keep)}
    for e,fe in zip(ed,f): j=pos[e[1]]; W2[0,j]+=fe; W2[j,0]+=fe; W2[1,j]+=e[2]-fe; W2[j,1]+=e[2]-fe
    C2=None; n2=len(keep); XX=((np.arange(1<<n2)[:,None]>>np.arange(n2))&1).astype(float); S2=(((XX@W2)*(1-XX)).sum(1)).reshape(1<<(n2-7),128).min(0); r=np.arange(128); sep=((r&1)!=(r>>1&1))
    e1=np.abs(S2-S)[~sep].max(); e2=(S2-(S-g))[sep].max(); e3=(S[Z]-g)-S2[Z]
    if e1>1e-6 or e2>1e-6 or e3>1e-6 or (f<-1e-9).any() or (f>w+1e-9).any(): bad+=1; print('BAD',e1,e2,e3)
    Z2=int(rng.choice(Zall))|1; q=solve([(Z,outer(Z)),(Z2,outer(Z2))]); two_ok+=q is not None; two_no+=q is None
print('RESULT tested',done,'with >=3 inner K vertices',nontriv,'violations',bad,'| star for two random Z: ok',two_ok,'no star',two_no)
