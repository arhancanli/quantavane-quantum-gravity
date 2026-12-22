"""SPLIT test, corrected: d = max{d : F - g - d*u in Phi}, u interior of Phi; d<0 = violation (infeasible lambda was silently skipped in split5/6). usage: seed secs ninner mode [t-independent]"""
import sys
src=open('split5.py').read(); pre,loop=src.split('best=0;starts=0')
mode0=sys.argv[4]; sys.argv[4]='hec5'; exec(pre); mode=mode0
pc=np.array([bin(X).count('1') for X in range(32)])
u=(5-pc)*(1+pc)+pc*(6-pc); u=u/u.mean()
HA=np.zeros((M,31)); HB=np.zeros((M,31))
for X in range(M):
    if X!=full: HA[X,(full^X)-1]=1
    if X: HB[X,X-1]=1
bell=np.array([[X>>i&1 for i in range(5)] for X in range(M)],float)
Z=np.zeros((nf,31))
if mode=='hec5': Eq=np.hstack([HA,HB,u[:,None]]); Aub=np.block([[-A,Z,np.zeros((nf,1))],[Z,-A,np.zeros((nf,1))]]); lb=[None]*62
if mode=='oneside': Eq=np.hstack([HA,bell,u[:,None]]); Aub=np.hstack([-A,np.zeros((nf,6))]); lb=[None]*31+[0]*5
if mode=='Ronly':
    A2=np.zeros((nf,31)); HR=np.zeros((M,31))
    for m in range(1,31): A2[:,min(m,full^m)-1]+=A[:,m-1]; HR[m,min(m,full^m)-1]=1
    Eq=np.hstack([HR,bell,1-bell,u[:,None]]); Aub=np.hstack([-A2,np.zeros((nf,11))]); lb=[None]*31+[0]*10
Aub=sp.csr_matrix(Aub); nv=Eq.shape[1]; bnd=[(l,None) for l in lb]+[(None,None)]; c0=np.zeros(nv); c0[-1]=-1
def member(F):
    r=linprog(c0,A_ub=Aub,b_ub=np.zeros(Aub.shape[0]),A_eq=Eq,b_eq=F-gof(F),bounds=bnd,method='highs')
    if r.status!=0: return None,None
    return r.x[-1],-r.eqlin.marginals
if __name__=='__main__':
    best=0;hits=0;starts=0;t0=time.time();hist=[]
    while time.time()-t0<secs:
        starts+=1; c=np.zeros(E)
        for k,(a,b) in enumerate(ed):
            if (a,b)==(0,1): continue
            if a<=1: c[k]=rng.integers(0,6)*(rng.random()<.6)
            elif rng.random()<.45: c[k]=rng.integers(1,3)
        if c.sum()==0: continue
        c/=c.sum(); last=9; path=[]
        for it in range(30):
            F,_=Fof(c); d,e=member(F)
            if d is None: print('LP status'); break
            path.append(d)
            if d>last-1e-7: break
            last=d; cc,val=step(e,c)
            if cc is None or cc.sum()<.5: break
            c=cc
        m=min(path); hist.append((path[0],m))
        if m<-1e-6: hits+=1
        if m<best-1e-6: best=m; np.save(f's7_{mode}_{n}_{seed}.npy',c); print(starts,'g',round(gof(Fof(c)[0]),4),'path',np.round(path,5)[:12],flush=True)
    h=np.array(hist); print('DONE',mode,'n',n,'starts',starts,'violations',hits,'at start',(h[:,0]<-1e-7).sum(),'best',best,'secs',round(time.time()-t0,1))
