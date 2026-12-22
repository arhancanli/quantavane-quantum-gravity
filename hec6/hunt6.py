"""Random six-party graphs of the Ju-Czech shape (A on u-vertices, B on v-vertices joining pairs of u's). Keep those whose Bell pair
cannot be extracted on their own vertices; report the vertex-type count of the target so the full program can decide them."""
import sys,time,random,json; import numpy as np; from multiprocessing import Pool; from bellx import *; import rt
def rnd(rg):
    k=rg.choice([3,4,4,4,5]); us=[f'u{i}' for i in range(k)]; prs=list(itertools.combinations(range(k),2)); nv=rg.randint(3,min(6,len(prs))); vs=rg.sample(prs,nv); ex=[f'w{i}' for i in range(rg.choice([0,0,1,2]))]
    E=[]; o='CDEFO'
    for a,b in vs: v=f'v{a}{b}'; E+=[(f'u{a}',v,1),(f'u{b}',v,1),(v,'B',1)]+[(v,rg.choice(o),1)]*(rg.random()<.95)
    deg={u:sum(u in e[:2] for e in E) for u in us}
    for w in ex:
        u=rg.choice(us); E.append((u,w,1)); deg[u]+=1; E+=[(w,x,1) for x in rg.sample(o,rg.choice([2,3]))]
    for u in us:
        a=rg.choice([1,1,2]); E.append((u,'A',a)); 
        if rg.random()<.5: E.append((u,rg.choice(o),1))
    return us+[f'v{a}{b}' for a,b in vs]+ex,E
def job(seed):
    rg=random.Random(seed); t=time.time(); n0=n1=0; out=[]
    while time.time()-t<48:
        I,E=rnd(rg); n,W=build(6,I,E,dict(zip('ABCDEFO',range(7)))); n0+=1
        r=reweight(6,n,W)
        if not r: continue
        n1+=1
        if r['ok'] is False:
            T=[int(round(2*x)) for x in r['T']]; g=np.gcd.reduce(T); T=[int(x//g) for x in T]; st,_,Ty=rt.best_types(T,6,400); out.append((len(Ty) if Ty else 10**6,round(float(r['gap']),4),float(r['gamma']),T,I,E))
    return n0,n1,out
if __name__=='__main__':
    s=int(sys.argv[1])
    with Pool(5) as P: R=P.map(job,range(s,s+5))
    H=sum((r[2] for r in R),[]); H.sort(key=lambda h:h[0]); print('graphs',sum(r[0] for r in R),'with I(A:B)>0',sum(r[1] for r in R),'not repairable on own vertices',len(H),'types known',sum(h[0]<10**6 for h in H)); print([h[:3] for h in H[:15]])
    json.dump(H,open(f'data/hunt_{s}.json','w'))
