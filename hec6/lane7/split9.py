"""SPLIT test, pure case done right: state (c,w), w>=Lip(F), and S(AB)=w(T): c(dU)>=w(T\\U) for every U containing A,B. d = max{d: F-g=HA S1+HB S2, all facet values >=d}. usage: seed secs ninner mode"""
import sys
_s=open('split8.py').read(); exec(_s.split("def step(e,c")[0]); exec('def randc'+_s.split('def randc')[1].split("if __name__")[0])
side2=side.copy(); side2[:,1]=1; D2=np.array([side2[:,a]^side2[:,b] for a,b in ed]).T.astype(float); offT=1-side[:,2:2+t].astype(float)  # terminals not in U
def member(F,g):
    r=linprog(c0,A_ub=Aub,b_ub=np.zeros(Aub.shape[0]),A_eq=Eq,b_eq=F-g,bounds=[(None,None)]*nv,method='highs')
    if r.status!=0: return None,None
    return r.x[-1],-r.eqlin.marginals
def step(e,c,extra=None):
    """min e.F-(sum e)g, g=(F0+FT-w(T))/2>=0 automatically from the constraints; total weight 1"""
    F,arg=Fof(c); be=e.sum(); neg=[X for X in range(M) if e[X]<-1e-9 or X in(0,full)]; pos=[X for X in range(M) if e[X]>1e-9]
    J={X:E+t+j for j,X in enumerate(neg)}; nv=E+t+len(neg); obj=np.zeros(nv)
    for X in pos: obj[:E]+=e[X]*D[arg[X]]
    for X in neg:
        if e[X]<-1e-9: obj[J[X]]+=e[X]
    if be>=0: obj[J[0]]-=be/2; obj[J[full]]-=be/2
    else: obj[:E]-=be/2*(D[arg[0]]+D[arg[full]])
    obj[E:E+t]+=be/2; rows=[]
    for i in range(t):
        for X,Y in ((1<<i,0),(full^(1<<i),full)):
            r=np.zeros(nv); r[:E]=D[arg[X]]; r[E+i]=-1; r[J[Y]]-=1; rows.append(r)
    act=set((X,arg[X]) for X in neg); act2=set([0])
    for it in range(80):
        R=list(rows)
        for X,k in act: r=np.zeros(nv); r[J[X]]=1; r[:E]-=D[k]; R.append(r)
        for k in act2: r=np.zeros(nv); r[E:E+t]=offT[k]; r[:E]-=D2[k]; R.append(r)
        res=linprog(obj,A_ub=np.array(R),b_ub=np.zeros(len(R)),A_eq=np.r_[np.ones(E),np.zeros(nv-E)][None],b_eq=[1],bounds=[(0,None)]*nv,method='highs')
        if res.status!=0: return None,None,None
        cc=res.x[:E]; ww=res.x[E:E+t]; FF,aa=Fof(cc); new=0
        for X in neg:
            if res.x[J[X]]>FF[X]+1e-9 and (X,aa[X]) not in act: act.add((X,aa[X])); new+=1
        sl=D2@cc-offT@ww; k=int(sl.argmin())
        if sl[k]<-1e-9 and k not in act2: act2.add(k); new+=1
        if not new: break
    return cc,ww,res.fun
def start():
    """random c; repair to a pure start: smallest addition of A-tau, B-tau, A-B weight making (c,w) admissible (LP with random cost)"""
    c=randc(); e=rng.random(E)*0; 
    # LP: minimise random cost of added weight on edges at A,B so that independence and Lipschitz hold for the current cuts
    F,arg=Fof(c); return c
def ok(c,w): 
    F,_=Fof(c); return (w>=wof(F)-1e-7).all() and (D2@c-offT@w).min()>-1e-7
if __name__=='__main__':
    best=0;hits=0;starts=0;t0=time.time();hist=[]
    while time.time()-t0<secs:
        starts+=1; c=randc()
        # random admissible point: LP with random objective e (a random dual facet from the membership LP at c)
        F,_=Fof(c); d,e=member(F,gof(F))
        if d is None: continue
        last=9; path=[]
        for it in range(30):
            c2,w,val=step(e,c)
            if c2 is None: break
            c=c2; F,_=Fof(c); g=(F[0]+F[full]-w.sum())/2; d,e=member(F,g)
            if d is None: break
            path.append(d)
            if d>last-1e-7: break
            last=d
        if not path: continue
        m=min(path); hist.append((path[0],m))
        if m<-1e-6: hits+=1
        if m<best-1e-6: best=m; np.save(f's9_{mode}_{n}_{seed}.npy',np.r_[c,w]); print(starts,'g',round(g,4),'admissible',ok(c,w),'path',np.round(path,5)[:12],flush=True)
    h=np.array(hist); print('DONE',mode,'n',n,'starts',starts,'violations',hits,'at first',(h[:,0]<-1e-7).sum(),'best',best,'secs',round(time.time()-t0,1))
