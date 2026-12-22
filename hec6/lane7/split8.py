"""SPLIT test with g>=0 imposed. d = max{d: F-g = HA S1 + HB S2, every facet value of S1,S2 >= d}; d<0 = violation. usage: seed secs ninner mode"""
import sys
src=open('split5.py').read(); pre=src.split('best=0;starts=0')[0]
mode0=sys.argv[4]; sys.argv[4]='hec5'; exec(pre); mode=mode0
HA=np.zeros((M,31)); HB=np.zeros((M,31))
for X in range(M):
    if X!=full: HA[X,(full^X)-1]=1
    if X: HB[X,X-1]=1
bell=np.array([[X>>i&1 for i in range(5)] for X in range(M)],float); Z=np.zeros((nf,31)); one=np.ones((nf,1)); z0=np.zeros((M,1))
if mode=='hec5': Eq=np.hstack([HA,HB,z0]); Aub=np.block([[-A,Z,one],[Z,-A,one]])
if mode=='oneside': Eq=np.hstack([HA,bell,z0]); Aub=np.block([[-A,np.zeros((nf,5)),one],[np.zeros((5,31)),-np.eye(5),np.ones((5,1))]])
Aub=sp.csr_matrix(Aub); nv=Eq.shape[1]; c0=np.zeros(nv); c0[-1]=-1
def member(F):
    r=linprog(c0,A_ub=Aub,b_ub=np.zeros(Aub.shape[0]),A_eq=Eq,b_eq=F-gof(F),bounds=[(None,None)]*nv,method='highs')
    if r.status!=0: return None,None
    return r.x[-1],-r.eqlin.marginals
def step(e,c,W=1.0):
    """min e.F - (sum e) g over graphs with total weight 1 and g>=0; f0,fT and negative-coefficient F are variables with lazy cuts, positive ones use the current cut"""
    F,arg=Fof(c); be=e.sum(); neg=[X for X in range(M) if e[X]<-1e-9 or X in(0,full)]; pos=[X for X in range(M) if e[X]>1e-9]
    J={X:E+t+j for j,X in enumerate(neg)}; nv=E+t+len(neg); obj=np.zeros(nv)
    for X in pos: obj[:E]+=e[X]*D[arg[X]]
    for X in neg: 
        if e[X]<-1e-9: obj[J[X]]+=e[X]
    # g=(f0+fT-w)/2 ; objective -be*g needs f0,fT large if be>0; if be<0 use upper bounds by current cut (still a valid upper bound of the true value)
    if be>=0: obj[J[0]]-=be/2; obj[J[full]]-=be/2
    else: obj[:E]-=be/2*(D[arg[0]]+D[arg[full]])
    obj[E:E+t]+=be/2; rows=[]
    for i in range(t):
        for X,Y in ((1<<i,0),(full^(1<<i),full)):
            r=np.zeros(nv); r[:E]=D[arg[X]]; r[E+i]=-1; r[J[Y]]-=1; rows.append(r)
    r=np.zeros(nv); r[J[0]]=-1; r[J[full]]=-1; r[E:E+t]=1; rows.append(r)
    act=set((X,arg[X]) for X in neg)
    for it in range(60):
        R=list(rows)
        for X,k in act: r=np.zeros(nv); r[J[X]]=1; r[:E]-=D[k]; R.append(r)
        res=linprog(obj,A_ub=np.array(R),b_ub=np.zeros(len(R)),A_eq=np.r_[np.ones(E),np.zeros(nv-E)][None],b_eq=[W],bounds=[(0,None)]*nv,method='highs')
        if res.status!=0: return None,None
        cc=res.x[:E]; FF,aa=Fof(cc); new=0
        for X in neg:
            if res.x[J[X]]>FF[X]+1e-9 and (X,aa[X]) not in act: act.add((X,aa[X])); new+=1
        if not new: break
    return cc,res.fun
def randc():
    c=np.zeros(E); pA,pB,pI=rng.choice([.4,.6,1]),rng.choice([.4,.6,1]),rng.choice([.2,.35,.5])
    for k,(a,b) in enumerate(ed):
        if (a,b)==(0,1): continue
        if a==0: c[k]=rng.integers(1,6)*(rng.random()<pA)
        elif a==1: c[k]=rng.integers(1,6)*(rng.random()<pB)
        elif rng.random()<pI: c[k]=rng.integers(1,3)
    g=gof(Fof(c)[0]); 
    if g<0: c[0]+=-g
    return c/max(c.sum(),1e-9)
if __name__=='__main__':
    best=0;hits=0;starts=0;t0=time.time();hist=[];ex=None
    while time.time()-t0<secs:
        starts+=1; c=randc(); last=9; path=[]
        for it in range(30):
            F,_=Fof(c); d,e=member(F)
            if d is None: break
            path.append(d); g=gof(F)
            if d>last-1e-7: break
            last=d; cc,val=step(e,c)
            if cc is None: break
            c=cc
        if not path: continue
        m=min(path); hist.append((path[0],m))
        if m<-1e-6: hits+=1
        if m<best-1e-6: best=m; np.save(f's8_{mode}_{n}_{seed}.npy',c); print(starts,'g',round(g,4),'path',np.round(path,5)[:12],flush=True)
    h=np.array(hist); print('DONE',mode,'n',n,'starts',starts,'violations',hits,'at start',(h[:,0]<-1e-7).sum(),'best',best,'secs',round(time.time()-t0,1))
