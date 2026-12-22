"""Coordinator's own check of the star identity, written from the statement only. Star graph: centre region X leg a, outer region O leg b (both
huge), others y. For J containing X: S = min(a+y(J), b+Y-y(J)); for J without X and O: S = y(J). For a reduction balanced on (X,O):
e(S_star) must equal sum_{J with X} q_J min(0, c-2y(J)), c = b-a+Y, whose sign for all c is the majorisation condition. Exact integers."""
import itertools,json,random,sys; sys.path.insert(0,'lcc'); from lcc_test import parse
rg=random.Random(5); P='ABCDEFGO'
def star(q,leg,parties):
    T=sum(leg.values()); return sum(c*min(sum(leg[p] for p in J),T-sum(leg[p] for p in J)) for J,c in q.items())
def red(q,X,O,parties):
    r={}
    for J,c in q.items():
        K=J if O not in J else frozenset(parties)-J
        if X in K: r[K-{X}]=r.get(K-{X},0)+c
    return r
def run(name,q,parties,n=400):
    pairs=ok=neg=0
    for X,O in itertools.permutations(parties,2):
        r=red(q,X,O,parties); ot=[p for p in parties if p not in(X,O)]
        if sum(r.values()) or any(sum(c for K,c in r.items() if y in K) for y in ot): continue
        pairs+=1
        for _ in range(n):
            y={p:rg.randint(0,9) for p in ot}; Y=sum(y.values()); a=1000+rg.randint(0,60); b=1000+rg.randint(0,60); v=star(q,{**y,X:a,O:b},parties); c=b-a+Y
            nonX=sum(k*sum(y[p] for p in (J if O not in J else frozenset(parties)-J)) for J,k in q.items() if X not in (J if O not in J else frozenset(parties)-J))
            h=sum(k*min(0,c-2*sum(y[p] for p in K)) for K,k in r.items()); ok+=(v==h+nonX and nonX==0); neg+=v<0
    print(name,'saturating pairs',pairs,'identity holds',ok,'of',pairs*n,'negative values',neg)
tex=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex').read(); F=parse(tex[tex.index('label{app:facet-examples}'):])
for i,q in enumerate(F): run(f'facet {i}',q,P,120)
sub=[frozenset(c) for k in range(1,7) for c in itertools.combinations('ABCDEF',k)]; rows=json.load(open('hec6/data/facets_n6.json'))
for j in (5,4000,60000): q={s:c for s,c in zip(sub,rows[j]) if c}; run(f'catalogue {j}',q,'ABCDEFO',60); run(f'  negated {j} (must go negative)',{s:-c for s,c in q.items()},'ABCDEFO',60)
