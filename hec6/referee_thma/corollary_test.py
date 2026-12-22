"""Corollary on real data: for (14), every pair p,q with <=3 distinct positive separating regions must satisfy
(14) - (value/2) I(p:q) >= 0 on every graph. Checked exactly on G7, reweighted G7 and random graphs. Control: pair AB (4 regions) must fail.
Also recounts facet F1 (its factored form is expanded here)."""
import sys, re, random, time, itertools, numpy as np
sys.path.insert(0,sys.argv[1]); from graph_test import g7,entropies,regions,bits
N='ABCDEFGO'; L=[(5,'ACDE'),(4,'BCDF'),(4,'BCEG'),(5,'ACFG')]; R=[(4,'B'),(2,'ADE'),(3,'ACEF'),(2,'BCDEF'),(1,'ACDG'),(2,'AFG'),(2,'BCEFG')]
T=L+[(-c,r) for c,r in R]; key=lambda s: tuple(int(c in s) for c in N) if 'B' not in s else tuple(int(c not in s) for c in N)
def count(T):
    o={}
    for p,q in itertools.combinations(N,2):
        v=sum(c for c,r in T if (p in r)!=(q in r)); o[p+q]=(v,len({key(r) for c,r in T if c>0 and (p in r)!=(q in r)}))
    return {k:v for k,v in o.items() if v[0]}
F1L="5(ACDE ACFG EFG BCO)4(BCDF BCEG DGO)1(AD CD AEF CEF DEF AG DEG CFO ACO)"; F1R="5(D BO)4(BC F FG)3(A E GO)2(C AC DE G EG AEG AEFG ADO)1(ACD CE ACF EF BCEF ADEF BDEG DO CO O)"
ex=lambda s,g:[(g*int(c),r) for c,b in re.findall(r'(\d)\(([^)]*)\)',s) for r in b.split()]
f1=ex(F1L,1)+ex(F1R,-1); print('F1:',len(f1),'terms',count(f1)); P=count(T)
ev=lambda S,T:sum(c*int(S[key(r)]) for c,r in T); MI=lambda S,p,q:int(S[key(p)]+S[key(q)]-S[key(p+q)])
rng=random.Random(3); t0=time.time(); worst={k:None for k in P}; n=0; pos={k:0 for k in P}; f1min=9
while time.time()-t0<float(sys.argv[2]):
    if n==0 or rng.random()<.7:
        W,nt,_=g7()
        if n:
            for a,b in zip(*np.nonzero(np.triu(W))):
                if rng.random()<rng.choice([.1,.3]): W[a,b]=W[b,a]=rng.randint(0,3)
    else:
        nt=8; k=rng.randint(3,7); W=np.zeros((8+k,8+k),int); p=rng.uniform(.3,.8)
        for a in range(8+k):
            for b in range(max(a+1,8),8+k):
                if rng.random()<p: W[a,b]=W[b,a]=rng.randint(1,3)
    S=entropies(W,nt,bits(len(W)-nt),regions(nt)); e=ev(S,T); assert e>=0; f1min=min(f1min,ev(S,f1))
    for k,(v,m) in P.items():
        I=MI(S,*k); x=2*e-v*I; pos[k]+=I>0
        if worst[k] is None or x<worst[k]: worst[k]=x
    n+=1
print('graphs',n,'; pair:(value, positive regions, min of 2*(14)-value*I, graphs with I>0)'); print({k:P[k]+(worst[k],pos[k]) for k in P}); print('pairs with <=3 regions that fail:',[k for k in P if P[k][1]<=3 and worst[k]<0],'; min F1 seen',f1min); print('RESULT done')
