"""Blind hunt. starts: lane 2 library of failing LOCAL patterns (random draws on the 4-cube, not copied from any published example), random
removal order, regions grown on demand from all 2^n sets AX. usage: hunt.py seed cpu_seconds [maxW]"""
import sys,pickle,glob,json; from pc import *
def libgraph(c,W):                                   # 5-cube edges in lane 2 order
    E=[(v,v|1<<i) for v in range(32) for i in range(5) if not v>>i&1]; k=np.nonzero(c>1e-12)[0]; w=c[k]; return 32,np.array([E[e][0] for e in k]),np.array([E[e][1] for e in k]),w*NORM/w.sum(),[31,16]+[int(x) for x in W]
LIB=[(c,W) for f in sorted(glob.glob(HERE+'/../lane2/lib_*.pkl')) for c,W,_ in pickle.load(open(f,'rb'))]
def k4pats():
    out=[]; tr=[sum(1<<i for i in q) for q in itertools.combinations(range(6),3)]; pc=lambda x:bin(x).count('1')
    return [list(q) for q in itertools.combinations(tr,4) if all(pc(a&b)==1 for a,b in itertools.combinations(q,2))]
K4=k4pats()
def minregions(G,n,P,rng,tend=None):                 # greedy deletion: a minimal set of regions that still fails
    P=list(P)
    for X in list(rng.permutation(P)):
        Q=[y for y in P if y!=X]
        if Q and decide(G,n,None,0,Q,rng,grow=0,tend=tend)[0]<-TOL: P=Q
    return P
if __name__=='__main__':
    seed=int(sys.argv[1]); cpu=float(sys.argv[2]); mw=int(sys.argv[3]) if len(sys.argv)>3 else 8; rng=np.random.default_rng(seed); t0=time.process_time(); T=lambda:time.process_time()-t0; lib=[x for x in LIB if len(x[1])<=mw]; st=dict(starts=0,hit6=0,hit6_noK4=0,five=0); th5=[]; f=open(f'hunt_{seed}.jsonl','a'); pool=[]
    print('START',seed,'library',len(lib),[len(W) for _,W in lib],flush=True)
    while T()<cpu:
        c,W=lib[rng.integers(len(lib))]; G=libgraph(c,W); n=len(W); P=[sum(1<<k for k,x in enumerate(W) if x>>i&1) for i in range(4)]; tr=[]; st['starts']+=1; bad=False
        while n>6:
            v=int(rng.integers(n)); G2,th,P=remove(G,n,v,P,rng); tr.append(round(float(th),3))
            if G2 is None: bad=True; break
            G=G2; n-=1
        print(f'{T():.0f}s start',st['starts'],'W',len(W),'thetas',tr,'stuck' if bad else 'SIX',flush=True)
        if bad: continue
        r=decide(G,6,None,0,P,rng,grow=2)
        if r[0]>-TOL: print('   lost',r[0]); continue
        st['hit6']+=1; P=[X for X,z in zip(r[1].P,r[3]) if z>1e-7]; G=r[1].graph(r[2]); Pm=minregions(G,6,P,rng); hk=min(decide(G,6,None,0,q,rng,grow=0)[0] for q in K4); st['hit6_noK4']+=hk>-TOL
        print('   SIX-FAILURE h',round(r[0],4),'regions used',len(P),'minimal',[format(X,'06b') for X in Pm],'best K4 h',round(hk,4),'nodes',r[1].nv,flush=True); pool.append((G,Pm,hk)); pickle.dump(pool,open(f'pool_{seed}.pkl','wb'))
        a=[]
        for v in rng.permutation(6)[:3]:
            G5,th,P5=remove(G,6,int(v),P,rng); a.append(round(float(th),3)); th5.append(a[-1])
            if G5 is not None:
                r5=decide(G5,5,None,0,P5,rng,grow=4); print('   FIVE?? h',r5[0],flush=True); st['five']+=r5[0]<-TOL; pickle.dump((G5,P5,r5[0]),open(f'five_{seed}_{st["five"]}.pkl','wb'))
        f.write(json.dumps(dict(W=[int(x) for x in W],Pmin=[int(x) for x in Pm],hk=hk,theta=a))+'\n'); f.flush(); print('   to five: theta',a,f'{T():.0f}s',flush=True)
    print('RESULT',st,'theta max',max(th5,default=None),'n',len(th5),f'{T():.0f}s')
