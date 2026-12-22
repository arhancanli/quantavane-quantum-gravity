"""Conjecture SPLIT: pure case t=5: F - g = phi_A + phi_B with phi_A(X)=S1(T\\X), phi_B(X)=S2(X), S1,S2 in HEC_5. Alternating climb. usage: split5.py seed secs ninner [mode]"""
import sys,time,itertools,numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from hec5 import facets
seed,secs,n=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); mode=sys.argv[4] if len(sys.argv)>4 else 'hec5'
rng=np.random.default_rng(seed); t=5; M=32; full=31
f=facets(); 
if mode=='mmi': f={k:v for k,v in f.items() if v<=2}
if mode=='star': f={k:v for k,v in f.items() if v==0}
A=np.array(list(f))[:,1:].astype(float); nf=len(A)
Aub=sp.csr_matrix(np.block([[-A,np.zeros((nf,31)),np.zeros((nf,1))],[np.zeros((nf,31)),-A,np.zeros((nf,1))]]))
Eq=np.zeros((M,63)); 
for X in range(M):
    if X!=full: Eq[X,(full^X)-1]+=1
    if X: Eq[X,31+X-1]+=1
    Eq[X,62]=1
c0=np.zeros(63); c0[62]=-1
def member(F):
    r=linprog(c0,A_ub=Aub,b_ub=np.zeros(2*nf),A_eq=Eq,b_eq=F,bounds=[(None,None)]*63,method='highs')
    if r.status!=0: return None,None
    return r.x[62],-r.eqlin.marginals   # lambda, e with e.F=lambda
# graph: vertices A=0,B=1,tau=2..6, inner 7..; complete graph
V=2+t+n; ed=list(itertools.combinations(range(V),2)); E=len(ed)
cuts=np.arange(1<<(t+n)); side=np.zeros((len(cuts),V),bool); side[:,0]=1
for i in range(t+n): side[:,2+i]=cuts>>i&1
D=np.array([side[:,a]^side[:,b] for a,b in ed]).T.astype(float); lab=cuts&full
idx=[np.where(lab==X)[0] for X in range(M)]
def Fof(c):
    v=D@c; F=np.array([v[idx[X]].min() for X in range(M)]); arg=[idx[X][v[idx[X]].argmin()] for X in range(M)]; return F,arg
def wof(F): return np.array([max(F[X|1<<i]-F[X] if d else F[X]-F[X|1<<i] for X in range(M) if not X>>i&1 for d in (0,1)) for i in range(t)])
def gof(F): return (F[0]+F[full]-wof(F).sum())/2
def step(e,c):
    """min over graphs of e.F - (sum e) g(F), convex upper bound at current cuts, lazy cuts for the negative part"""
    F,arg=Fof(c); be=e.sum(); co=e.copy(); co[0]-=be/2; co[full]-=be/2; w=wof(F)
    pos=[X for X in range(M) if co[X]>1e-9]; neg=[X for X in range(M) if co[X]<-1e-9]
    # vars c(E), w(t), f(neg)
    obj=np.zeros(E+t+len(neg)); 
    for X in pos: obj[:E]+=co[X]*D[arg[X]]
    obj[E:E+t]=be/2
    for j,X in enumerate(neg): obj[E+t+j]=co[X]
    rows=[];rhs=[]
    # w_i >= F(i)-F(0), F(T-i)-F(T): upper bound positive part by current cut, lower f by variable -> use pendant form: w_i>=cut difference linearised: use variables u0,uT = f(0), f(T) if in neg
    n0=neg.index(0) if 0 in neg else None; nT=neg.index(full) if full in neg else None
    for i in range(t):
        for (X,Y,ny) in ((1<<i,0,n0),(full^(1<<i),full,nT)):
            r=np.zeros(len(obj)); r[:E]+=D[arg[X]]; r[E+i]-=1
            if ny is not None: r[E+t+ny]-=1
            else: r[:E]-=D[arg[Y]]
            rows.append(r);rhs.append(0)
    act=set((j,arg[X]) for j,X in enumerate(neg))
    for it in range(60):
        R=list(rows)
        for (j,k) in act:
            r=np.zeros(len(obj)); r[E+t+j]=1; r[:E]-=D[k]; R.append(r)
        res=linprog(obj,A_ub=np.array(R),b_ub=np.zeros(len(R)),A_eq=np.r_[np.ones(E),np.zeros(t+len(neg))][None],b_eq=[1],bounds=[(0,None)]*len(obj),method='highs')
        if res.status!=0: return None,None
        cc=res.x[:E]; FF,aa=Fof(cc); new=0
        for j,X in enumerate(neg):
            if res.x[E+t+j]>FF[X]+1e-9 and (j,aa[X]) not in act: act.add((j,aa[X])); new+=1
        if not new: break
    return cc,res.fun
best=0;starts=0;t0=time.time();hits=0;log=[]
while time.time()-t0<secs:
    starts+=1
    c=rng.random(E)*(rng.random(E)<rng.choice([.2,.4,.7])); c[0]=0; c[[ed.index((0,2+i)) for i in range(t)]]*=rng.choice([0,1]); c/=c.sum(); last=1
    ok=False
    for it in range(40):
        F,_=Fof(c); lam,e=member(F)
        if lam is None: break
        g=gof(F); d=lam-g
        if it and d>last-1e-7: break
        last=d
        cc,val=step(e+rng.random(M)*0,c)
        if cc is None: break
        c=cc
        if time.time()-t0>secs: break
    F,_=Fof(c); lam,e=member(F); 
    if lam is None: continue
    g=gof(F); d=lam-g; log.append(d)
    if d<best-1e-6 : best=d; np.save(f'split_{mode}_{n}_{seed}.npy',c); print(starts,'g',round(g,4),'lam-g',round(d,5),'its',it,flush=True)
    if d<-1e-6: hits+=1
print('DONE',mode,'n',n,'starts',starts,'violations',hits,'best',best,'secs',round(time.time()-t0,1), 'quantiles',np.round(np.quantile(log,[0,.1,.5,.9]),5))
