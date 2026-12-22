"""Exact test of lean/QGDChain.lean `chain_frac`: rows (region, weight) with regions a chain; h random with the prescribed terminal values;
2*sum y S(X) <= sum_{u,v} w|h(u)-h(v)| (ordered pairs), all cuts enumerated. Control: regions NOT a chain, where it may fail."""
import random
from fractions import Fraction as Q
rg=random.Random(5)
def S(n,w,k,X): return min(sum(w[u][v] for u in range(n) for v in range(n) if (c>>u&1) and not c>>v&1) for c in range(1<<n) if all((c>>i&1)==(i in X) for i in range(k)))
def one(chain):
    k=4; n=k+rg.randint(1,3); w=[[0]*n for _ in range(n)]
    for u in range(n):
        for v in range(u):
            if rg.random()<.7: w[u][v]=w[v][u]=rg.randint(1,4)
    o=rg.sample(range(k),k); rows=[(set(o[:rg.randint(0,k)]) if chain else {i for i in range(k) if rg.random()<.5},Q(rg.randint(0,5),rg.randint(1,3))) for _ in range(rg.randint(1,4))]
    tot=sum(y for _,y in rows); h=[sum((y for X,y in rows if i in X),Q(0)) for i in range(k)]+[tot*Q(rg.randint(0,6),6) for _ in range(n-k)]
    return 2*sum(y*S(n,w,k,X) for X,y in rows)<=sum(w[u][v]*abs(h[u]-h[v]) for u in range(n) for v in range(n))
print('chain rows: failures',sum(not one(True) for _ in range(1500)),'of 1500 | control, arbitrary rows: failures',sum(not one(False) for _ in range(1500)),'of 1500')
