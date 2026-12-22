"""Round-robin over label classes. usage: sweep.py t seed total_sec sec_per_start_cap [antichain|rest]"""
import pickle,glob,json; from homo import *; from classes import classes,antichain,perm,act
def sym(c,W,p,f):
    d=np.zeros(M); m=lambda v:(v&16)|(act(p,v&15)^f)
    for e in np.nonzero(c)[0]: a,b=m(E[e][0]),m(E[e][1]); d[IX[(min(a,b),max(a,b))]]=c[e]
    return d,[act(p,x)^f for x in W]
def onestart(real,LIB,rng):
    real=[int(x) for x in rng.permutation(real)]
    while True:
        c,W,_=LIB[rng.integers(len(LIB))]; best=None
        for _ in range(4):
            q=sym(c,W,perm[rng.integers(24)],15*int(rng.integers(2))); o=len(set(q[1])&set(real))
            if best is None or o>best[0]: best=(o,q)
        c,W=best[1]; virt=[x for x in W if x not in real]
        if len(virt)+len(real)<=13: break
    c=c*(1+rng.choice([0,.02,.1])*rng.random(M)); c/=c.sum()
    s=Stage(virt+real); h,z,b=s.extract(c,0)
    if h>-TOL: return 'nolocal',0,0,None
    virt=[int(x) for x in rng.permutation(virt)]; th=1
    for i,v in enumerate(virt):
        c2,th=remove(virt[i+1:]+real,v,c,rng)
        if c2 is None: return 'stuck',len(virt)-i,max(float(th),0),None
        c=c2
    s=Stage(real); h,z,b=s.extract(c,0); return ('HIT' if h<-TOL else 'lost'),0,1,(real,h,c,z,b)
if __name__=='__main__':
    t,seed,tot=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); C=[L for L in classes(t) if antichain(L)==(sys.argv[4]=='antichain')]; rng=np.random.default_rng(seed)
    if len(sys.argv)>5: C=eval(sys.argv[5])
    LIB=[x for f in sorted(glob.glob('lib_*.pkl')) for x in pickle.load(open(f,'rb'))]; st={L:dict(starts=0,HIT=0,lost=0,stuck=0,last={}) for L in C}; hits=[]; t0=time.time(); r=0; nm=lambda L:' '.join(format(x,'04b') for x in L); print('START',t,'classes',len(C),'library',len(LIB),flush=True); tag=f'sw{t}_{sys.argv[4]}_{seed}'
    while time.time()-t0<tot:
        for L in C:
            if time.time()-t0>tot: break
            a,left,th,info=onestart(list(L),LIB,rng)
            if a=='nolocal': continue
            d=st[L]; d['starts']+=1; d[a]=d.get(a,0)+1
            if a=='stuck': d['last'][left]=round(max(d['last'].get(left,0),th),3)
            if a=='HIT':
                hits.append((L,)+info); pickle.dump(hits,open(tag+'.pkl','wb'))
                if t==5 or d['HIT']==1: print('HIT',t,nm(L),'h',info[1],f'{time.time()-t0:.0f}s',flush=True)
        r+=1
        if r%5==0 or time.time()-t0>tot:
            json.dump({nm(L):d for L,d in st.items()},open(tag+'.json','w')); print('round',r,'starts',sum(d['starts'] for d in st.values()),'hits',sum(d['HIT'] for d in st.values()),'classes hit',sum(d['HIT']>0 for d in st.values()),f'{time.time()-t0:.0f}s',flush=True)
    print('RESULT',t,'classes',len(C),'starts',sum(d['starts'] for d in st.values()),'min per class',min(d['starts'] for d in st.values()),'hits',sum(d['HIT'] for d in st.values()),'classes hit',sum(d['HIT']>0 for d in st.values()))
