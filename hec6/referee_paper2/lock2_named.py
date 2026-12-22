"""Controls for lock2.py on the two graphs of the paper (failure is known there), same test L."""
import json,random,itertools,sys,io,contextlib,numpy as np
src=open('lock2.py').read().split("rng=random.Random(20261222)")[0];exec(src)
a='../../paper/anc/';rng=random.Random(7)
jc=json.load(open(a+'graph_JC.json'));names=list('AB')+list('CDEFGO');names+=sorted({v for e in jc['edges'] for v in e[:2]}-set(names))
W=np.zeros((len(names),)*2)
for x,y,w in jc['edges']:W[names.index(x),names.index(y)]+=w;W[names.index(y),names.index(x)]+=w
G=Gr(6,W);T='CDEFGO';print('G_0: g',G.g,'inner K',len(G.kin))
def side(R):
    R=set(R)
    if 'A' in R and 'B' in R or not R&{'A','B'}:return None
    if 'B' in R:R=set('ABCDEFGO')-R
    return sum(1<<T.index(q) for q in R-{'A'})
neg=[side(r) for c,r in jc['right']];print('all 7 negatives of (14): xi =',G.L(neg))
print('all Z: xi =',G.L(range(64)))
v=[G.L(sorted(set(chain(6,rng)+chain(6,rng)))) for _ in range(60)];print('60 random pairs of maximal chains: min xi',min(v))
inc=lambda x,y:(x&~y) and (y&~x)
p2=[(x,y) for x,y in itertools.combinations(neg,2)];print('pairs of negatives: min xi',min(G.L(p) for p in p2),len(p2))
t3=[c for c in itertools.combinations(neg,3)];anti=[c for c in t3 if all(inc(x,y) for x,y in itertools.combinations(c,2))]
r=[G.L(c) for c in anti];print('incomparable triples of negatives:',len(anti),'with xi<g:',sum(x<G.g-1e-6 for x in r))
nt=[c for c in t3 if c not in anti];r=[G.L(c) for c in nt];print('other triples:',len(nt),'min xi',min(r))
ex=json.load(open(a+'example_four.json'));m=4;pos=lambda x:1 if x==0 else 0 if x==15 else None
inn=[x for x in range(1,15)];ix={0:1,15:0};ix.update({x:10+i for i,x in enumerate(inn)});W=np.zeros((24,24))
for e in ex['cube_edges']:
    x,y=e[0],e[1];w=e[2] if len(e)>2 else 1;W[ix[x],ix[y]]+=w;W[ix[y],ix[x]]+=w
for q,x in enumerate(ex['labels']):W[2+q,ix[x]]+=1;W[ix[x],2+q]+=1
G=Gr(8,W);Z=[sum(1<<q for q in z) for z in ex['Z']];print('nine-party graph: g',G.g,'inner K',len(G.kin))
for k in (1,2,3,4):print(k,'of the Z_k:',[round(G.L(c),4) for c in itertools.combinations(Z,k)],flush=True)
