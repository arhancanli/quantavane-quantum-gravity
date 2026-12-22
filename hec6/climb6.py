"""Hill climb from the Ju-Czech graph merged to six parties, maximising the own-vertex repair gap per unit gamma."""
import sys,time,random,json; import numpy as np; from multiprocessing import Pool; from bellx import *; import rt
I0,E0=G7; o='CDEFO'; NM=dict(zip('ABCDEFO',range(7)))
def start(rg):
    p=rg.choice([('D','F'),('D','G'),('E','F'),('E','G')]); lab=[x for x in 'CDEFGO' if x!=p[1]]; mp={p[1]:p[0]}; rn={x:y for x,y in zip([x for x in lab if x!='O'],'CDEF')}; rn['O']='O'
    f=lambda x: x if x in 'AB' or x in I0 else rn[mp.get(x,x)]; return [(f(a) if a not in I0 else a,f(b) if b not in I0 else b,w) for a,b,w in E0]
def score(E):
    n,W=build(6,I0,E,NM); r=reweight(6,n,W); return (0,None) if not r else ((float(r['gap'])/float(r['gamma']) if r['ok'] is False else 0),r)
def mut(E,rg):
    E=list(E); 
    for _ in range(rg.choice([1,1,2])):
        i=rg.randrange(len(E)); a,b,w=E[i]; c=rg.random()
        if b in o and c<.6: E[i]=(a,rg.choice(o),w)
        elif c<.8: E[i]=(a,b,max(0,w+rg.choice([-1,1])))
        elif c<.9: E.append((rg.choice(I0),rg.choice(o+'AB'),1))
        else: E.append((*rg.sample(I0,2),1))
    return [e for e in E if e[2]>0]
def job(seed):
    rg=random.Random(seed); t=time.time(); E=start(rg); s,r=score(E); seen={}; n=0
    while time.time()-t<48:
        F=mut(E,rg); s2,r2=score(F); n+=1
        if s2>0:
            T=[int(round(2*x)) for x in r2['T']]; g=int(np.gcd.reduce(T)); T=tuple(int(x//g) for x in T); seen.setdefault(T,(round(s2,4),F))
        if s2>=s or rg.random()<np.exp((s2-s)/0.01)*.5: 
            if s2>0: E,s=F,s2
    return n,[(v[0],list(k),v[1]) for k,v in seen.items()]
def cnt(h): st,_,Ty=rt.best_types(h[1],6,400); return (len(Ty) if Ty else 10**6,*h)
if __name__=='__main__':
    s=int(sys.argv[1])
    with Pool(5) as P:
        R=P.map(job,range(s,s+5)); H=sum((r[1] for r in R),[]); H.sort(key=lambda h:-h[0]); H=P.map(cnt,H[:3000],chunksize=20)
    print('graphs tried',sum(r[0] for r in R),'distinct targets not repairable on own vertices',sum(len(r[1]) for r in R),'best gap',H[0][1]); H.sort(key=lambda h:h[0]); print('fewest types',[h[:2] for h in H[:12]],'under 150 types:',sum(h[0]<150 for h in H))
    json.dump(H,open(f'data/climb_{s}.json','w'))
