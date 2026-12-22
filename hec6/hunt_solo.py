"""One independent hunter: merges of catalogued seven-party counterexamples to six parties. Appends every verdict to a JSONL file at once."""
import sys,time,random,json,itertools; import numpy as np; from merge_hunt import merge,key,P; from colgen2 import colgen2; from exact39 import check
seed,sec=int(sys.argv[1]),float(sys.argv[2]); rg=random.Random(seed); L=open(P).read().split('\n')[1:200001]; t=time.time(); seen=set(); out=open(f'data/solo_{seed}.jsonl','a'); F=63
while time.time()-t<sec:
    S=[0]+list(map(int,L[rg.randrange(len(L))].split(','))); p,q=rg.sample(range(8),2); T=merge(S,p,q)
    val=lambda M:(T[F^(M&F)] if M>>6 else T[M]) if (M&F)!=F or not M>>6 else 0
    for X,Y in itertools.combinations(range(7),2):
        I=val(1<<X)+val(1<<Y)-val(1<<X|1<<Y)
        if I<=0: continue
        U=[0]+[2*T[m]-I*((m>>X&1)!=(m>>Y&1 if Y<6 else 0)) for m in range(1,64)]; g=int(np.gcd.reduce(U)); U=[u//g for u in U]; k=key(U)
        if k in seen: continue
        seen.add(k)
        for sd in (1,2,3):
            d=colgen2(U,6,tlimit=120,limit=6000,seed=sd)
            if d['status']!='timeout': break
        ex=check(U,d['sol']) if d['status']=='realisable' else None
        out.write(json.dumps(dict(status=d['status'],exact=bool(ex),types=d.get('types'),used=d.get('used'),sec=round(d.get('sec',0),1),try_=sd,U=None if ex else U))+'\n'); out.flush()
out.write(json.dumps(dict(status='END',exact=False))+'\n'); out.flush()
