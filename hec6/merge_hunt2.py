"""Merge two of the 8 parties of catalogued seven-party extreme rays with I(A:B)=2; for every pair (X,Y) of the 7 remaining parties with
I(X:Y)>0, test S - (I/2) Bell(X,Y). argv: seed, seconds. Exact integer check of every success."""
import sys,time,random,json,itertools,collections; import numpy as np; from multiprocessing import Pool; from colgen2 import colgen2; from exact39 import check
P=__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
def merge(S,p,q):                                        # parties 0..6, purifier 7; result: list over masks of 6 parties + purifier
    old=[x for x in range(8) if x!=q]; k=old.index(7) if q!=7 else old.index(p); pur=old[k]; named=[x for x in old if x!=pur]; T=[0]*64
    for m in range(1,64):
        M=0
        for i,x in enumerate(named):
            if m>>i&1: M|=1<<x; M|=(1<<q if x==p else 0)
        T[m]=S[M] if not M>>7&1 else S[255^M]
    return T
def solve2(U):
    for sd in (1,2,3):
        d=colgen2(U,6,tlimit=90,limit=6000,seed=sd)
        if d['status']!='timeout': break
    return d
def key(T): return tuple(sorted(T[1:]))
def job(a):
    seed,sec=a; rg=random.Random(seed); L=open(P).read().split('\n')[1:200001]; t=time.time(); c=collections.Counter(); bad=[]; seen=set(); big=0
    while time.time()-t<sec:
        S=[0]+list(map(int,L[rg.randrange(len(L))].split(','))); p,q=rg.sample(range(8),2); T=merge(S,p,q); F=63
        val=lambda M:(T[F^(M&F)] if M>>6 else T[M]) if (M&F)!=F or not M>>6 else 0
        for X,Y in itertools.combinations(range(7),2):
            I=val(1<<X)+val(1<<Y)-val(1<<X|1<<Y)
            if I<=0: continue
            U=[0]+[2*T[m]-I*((m>>X&1)!=(m>>Y&1 if Y<6 else 0)) for m in range(1,64)]; g=int(np.gcd.reduce(U)); U=[u//g for u in U]; k=key(U)
            if k in seen: c['repeat']+=1; continue
            seen.add(k); d=solve2(U); s=d['status']; c[s]+=1
            if s=='realisable':
                big=max(big,d['types']); c['exact' if check(U,d['sol']) else 'numerical only']+=1
            else: bad.append((s,d.get('types'),d.get('used'),U))
    return c,bad,big
if __name__=='__main__':
    s,sec=int(sys.argv[1]),float(sys.argv[2])
    with Pool(2) as Q: R=Q.map(job,[(s,sec),(s+1,sec)])
    C=sum((r[0] for r in R),collections.Counter()); B=sum((r[1] for r in R),[]); print('seed',s,dict(C),'largest type set',max(r[2] for r in R),'| unsettled',[b[:3] for b in B][:12]); json.dump(B,open(f'data/merge_unsettled_{s}.json','w'))
