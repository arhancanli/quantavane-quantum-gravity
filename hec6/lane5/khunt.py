# ---- hunt (run by run.py in every worker) ----
import json,traceback
def k4pats():
    out=[]; tr=[sum(1<<i for i in q) for q in itertools.combinations(range(6),3)]; pcn=lambda x:bin(x).count('1')
    return [list(q) for q in itertools.combinations(tr,4) if all(pcn(a&b)==1 for a,b in itertools.combinations(q,2))]
K4=k4pats()
def norm(G): w=np.array(G[3],float); return (int(G[0]),np.array(G[1],int),np.array(G[2],int),w*NORM/w.sum(),[int(x) for x in G[4]])
def gj(G): return [int(G[0]),[int(x) for x in G[1]],[int(x) for x in G[2]],[round(float(x),6) for x in G[3]],[int(x) for x in G[4]]]
def libstart(rng):                                   # A: blind library of failing 4-cube patterns (all boundary vertices are terminals)
    L_=LIBR; k=int(rng.integers(len(L_))); eu,ev,w,W=L_[k]; W=[int(x) for x in W]; return norm((32,eu,ev,w,[31,16]+W)),len(W),[sum(1<<k for k,x in enumerate(W) if x>>i&1) for i in range(4)]
def cubestart(rng):                                  # B: blind draw on the m-cube, m = 4..6, 8 labels that are all terminals, comparable labels joined
    m=int(rng.choice([4,5,6],p=[.2,.45,.35])); n=8; full=(1<<m)-1; lv=[x for x in range(1,full) if (1 if m==4 else 2)<=bin(x).count('1')<=(3 if m==4 else m-2+(rng.random()<.3))]; W=[int(x) for x in rng.permutation(lv)[:n]]; ed={}
    if len(W)<n: return None
    def add(a,b,w): ed[(a,b)]=ed.get((a,b),0)+w
    pd=rng.choice([.7,.9,1]); cov=[(x,y) for x in W for y in W if x!=y and x&y==x and not any(q!=x and q!=y and x&q==x and q&y==q for q in W)]
    if len(cov)<6: return None
    for x,y in cov:
        if rng.random()<pd: add(x,y,int(rng.integers(1,3)) if rng.random()<.2 else 1)
    for i,x in enumerate(W):
        u,d=rng.integers(0,4),rng.integers(0,4)
        if u: add(x,full,u)
        if d: add(0,x,d)
        add(x,1<<m|x,int(rng.integers(1,3)))
    nd=sorted({z for e in ed for z in e}|{0,full}); ix={z:i for i,z in enumerate(nd)}; return norm((len(nd),[ix[a] for a,_ in ed],[ix[b] for _,b in ed],list(ed.values()),[ix[full],ix[0]]+[ix[1<<m|x] for x in W])),n,[sum(1<<k for k,x in enumerate(W) if x>>i&1) for i in range(m)]
def canon(P,n):                                      # region pattern up to renaming terminals and swapping A with B
    F=(1<<n)-1; best=None
    for p in itertools.permutations(range(n)):
        Q=[sum(1<<p[i] for i in range(n) if X>>i&1) for X in P]
        for q in (Q,[F^x for x in Q]):
            q=tuple(sorted(q)); best=q if best is None or q<best else best
    return list(best)
def minregions(G,n,P,rng,tend):
    P=list(P)
    for X in [int(x) for x in rng.permutation(P)]:
        Q=[y for y in P if y!=X]
        if Q and decide(G,n,None,0,Q,rng,grow=0,tend=tend)[0]<-TOL: P=Q
    return P
class Log:
    def __init__(s,w): s.f=open(f'out_{w}.jsonl','a'); s.w=w; s.t0=time.time()
    def __call__(s,**d): d.update(w=s.w,t=round(time.time()-s.t0)); s.f.write(json.dumps(d,default=lambda o:o.item() if hasattr(o,'item') else str(o))+'\n'); s.f.flush()
def six_info(G,P,rng,tend):
    r=decide(G,6,None,0,P,rng,grow=2,tend=tend)
    if r[0]>-TOL: return None
    G=r[1].graph(r[2]); P=[X for X,z in zip(r[1].P,r[3]) if z>1e-7]; Pm=minregions(G,6,P,rng,tend); hk=min(decide(G,6,None,0,q,rng,grow=0,tend=tend)[0] for q in K4); return G,P,Pm,float(r[0]),float(hk)
def control(rng,log,LIM,tos=(6,)):
    """one blind start: down to six terminals"""
    kind='A' if rng.random()<.5 else 'B'; g=libstart(rng) if kind=='A' else cubestart(rng)
    if g is None: return None
    G,n,P=g; tend=time.time()+LIM; n0=n; r=decide(G,n,None,0,P,rng,grow=0,tend=tend)
    if r[0]>-TOL: log(ev='draw',kind=kind,m=len(P),fail=0); return None
    emptytest(r[1],r[3],r[4],rng,log,tos,kind,3); m0=len(P); tr=[]
    while n>6:
        v=int(rng.integers(n)); G2,th,P=remove(G,n,v,P,rng,tend=min(tend,time.time()+LIM/2)); tr.append(round(float(th),3))
        if G2 is None: log(ev='six',kind=kind,m0=m0,n0=n0,hit=0,at=n,th=tr); return None
        G=G2; n-=1
    q=six_info(G,P,rng,time.time()+LIM)
    if q is None: log(ev='six',kind=kind,m0=m0,n0=n0,hit=0,at=6,th=tr); return None
    G,P,Pm,h,hk=q; log(ev='six',kind=kind,m0=m0,n0=n0,hit=1,h=h,th=tr,used=len(P),Pmin=Pm,mmin=len(Pm),hk=hk,G=gj(G)); return G,P,kind,hk
def mutate(G,n,P,rng,tend):                          # walk inside the failing cone
    r=decide(G,n,None,0,P,rng,grow=1,tend=tend)
    if r[0]>-TOL: return G,P
    h,cb,c,zz,bb,ac,_=r; d=cb.worst(zz,bb,None,0,ac,reward=rng.choice([.001,.003,.01])*rng.random(cb.M)*(rng.random(cb.M)<.5),tend=tend); G2=cb.graph(d); r=decide(G2,n,None,0,cb.P,rng,grow=0,tend=tend); return (G2,r[1].P) if r[0]<-TOL else (G,P)
def five(src,G,P,rng,log,LIM,best):
    tend=time.time()+LIM; P=list(P)
    if rng.random()<.5:
        r=decide(G,6,None,0,P,rng,grow=0,tend=tend)
        if r[0]<-TOL: emptytest(r[1],r[3],r[4],rng,log,(5,),src,3)
    if rng.random()<.8: G,P=mutate(G,6,P,rng,tend)
    mode='grow'
    if rng.random()<.35:                             # add a published region pattern under a random renaming
        p=rng.permutation(6); X=PUB[int(rng.integers(len(PUB)))]; Q=uniq(P+[sum(1<<int(p[i]) for i in range(6) if x>>i&1) for x in X])
        try: cube(6,Q,700); P=Q; mode='pub'
        except TooBig: pass
    v=int(rng.integers(6)); lg=[]
    try: G5,th,P5=remove(G,6,v,P,rng,rounds=24,kicks=5,cap=700 if mode=='pub' else 500,tend=tend,log=lg)
    except TimeoutError: log(ev='five',src=src,mode=mode,hit=0,to=1,th=max([a[0] for a in lg],default=-1),m=lg[-1][2] if lg else 0); return
    d=dict(ev='five',src=src,mode=mode,hit=0,th=round(float(th),4),m=len(P5),P5=uniq([dropbit(X,v) for X in P5]) if G5 is None else P5)
    if G5 is not None:
        r=decide(G5,5,None,0,P5,rng,grow=6); d.update(hit=int(r[0]<-TOL),h=float(r[0]),G=gj(G5))
    elif th>best[0]+.01: best[0]=th; d.update(best=1,G6=gj(G),v=v)
    log(**d)
def flowlp(cb,zz,bb,tl,verbose=False):               # exact polynomial-size form: every negative entropy is a flow. returns (minimum, status, c)
    N=np.nonzero(bb>0)[0]; M=cb.M; nv=cb.nv; k=len(N); eu,ev=cb.eu,cb.ev; h=highspy.Highs(); [h.setOptionValue(a,b) for a,b in (('output_flag',verbose),('threads',1),('solver','ipm'),('run_crossover','off'),('time_limit',float(tl)))]
    n=M+2*k*M; cost=np.zeros(n); cost[:M]=zz[cb.dr]; val=[]; ri=[]; ci=[]; lo=[]; up=[]; nr=0
    ri.append(np.zeros(M,int)); ci.append(np.arange(M)); val.append(np.ones(M)); lo.append([-inf]); up.append([NORM]); nr=1
    for j,r in enumerate(N):
        p=M+2*j*M; q=p+M; e=np.arange(M); ri+=[nr+e]*3; ci+=[p+e,q+e,e]; val+=[np.ones(M),np.ones(M),-np.ones(M)]; lo.append([-inf]*M); up.append([0.0]*M); nr+=M
        side=np.zeros(nv,int); 
        for t in range(cb.n+2): side[cb.tn[t]]=1 if cb.mask[r]>>t&1 else 2
        src=(side==1); cost[p:q]-=bb[r]*(src[eu].astype(float)-src[ev]); cost[q:q+M]+=bb[r]*(src[eu].astype(float)-src[ev])
        free=np.nonzero(side==0)[0]; row=np.full(nv,-1); row[free]=nr+np.arange(len(free))
        for a,sg in ((eu,1.0),(ev,-1.0)):
            m=row[a]>=0; ri+=[row[a][m]]*2; ci+=[p+e[m],q+e[m]]; val+=[np.full(m.sum(),sg),np.full(m.sum(),-sg)]
        lo.append([0.0]*len(free)); up.append([0.0]*len(free)); nr+=len(free)
    ri=np.concatenate(ri); ci=np.concatenate(ci); val=np.concatenate(val); o=np.lexsort((ri,ci)); ri,ci,val=ri[o],ci[o],val[o]
    lp=highspy.HighsLp(); lp.num_col_=n; lp.num_row_=nr; lp.col_cost_=cost; lp.col_lower_=np.zeros(n); lp.col_upper_=np.full(n,inf); lp.row_lower_=np.concatenate(lo).astype(float); lp.row_upper_=np.concatenate(up).astype(float)
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise; lp.a_matrix_.start_=np.searchsorted(ci,np.arange(n+1)).astype(np.int32); lp.a_matrix_.index_=ri.astype(np.int32); lp.a_matrix_.value_=val; h.passModel(lp); h.run()
    inf_=h.getInfo(); return inf_.objective_function_value,str(h.getModelStatus()).split('.')[-1],np.maximum(np.array(h.getSolution().col_value)[:M],0) if n else None
def facetjob(k,log,tl):                              # E: published facet, terminal v emptied, Bell part removed: still valid?
    i,v=JOBS[k]; q={int(r):c for r,c in FAC[i]}; n=6 if v is None else 5; q=bellpart(q if v is None else empty(q,6,v),n); t=time.time(); R=[r for r,c in q.items() if c>0]; F=1<<n; cb=GenCube(n,R,20000)
    d=dict(ev='empty',facet=i,v=v,n=n,seppos=sum(r<F for r in R),nodes=cb.nv,edges=cb.M); zz=np.array([q[r] for r in R],float); bb=np.zeros(cb.nr)
    for r,c in q.items():
        if c<0: bb[r]=-c
    fv,st,c=flowlp(cb,zz,bb,tl); val=float(zz@np.array([c[cb.dr==j].sum() for j in range(len(R))])-bb@cb.S(c)[0]); d.update(val=val,lo=float(fv),status=st,cut=int(st!='kOptimal'))
    if val<-TOL: d['G']=gj(cb.graph(c))
    d['sec']=round(time.time()-t); log(**d)
def ineq(cb,zz,bb):                                   # the violated form e - Bell part as {region: coefficient}
    F=1<<cb.n; q={}
    for i,X in enumerate(cb.P): q[X]=q.get(X,0)+float(zz[i])
    q[2*F-1]=q.get(2*F-1,0)+float(zz[cb.m])
    for r in np.nonzero(bb>0)[0]: q[int(r)]=q.get(int(r),0)-float(bb[r])
    return {r:c for r,c in q.items() if abs(c)>1e-9}
def minimum(q,n,tl=60):                               # min over all graphs of weight NORM, by the flow LP
    R=[r for r,c in q.items() if c>0]; cb=GenCube(n,R,3000); zz=np.array([q[r] for r in R]); bb=np.zeros(cb.nr)
    for r,c in q.items():
        if c<0: bb[r]=-c
    fv,st,c=flowlp(cb,zz,bb,tl); val=float(zz@np.array([c[cb.dr==j].sum() for j in range(len(R))])-bb@cb.S(c)[0]); return (val if val<-TOL else fv if st=='kOptimal' else None),cb,c
def emptytest(cb,zz,bb,rng,log,tos,src,k):            # empty random terminals until n = to; valid inequality stays valid, does the Bell part still not come off?
    q0=ineq(cb,zz,bb)
    for to in tos:
        for _ in range(k):
            q=q0; n=cb.n
            while n>to: q=empty(q,n,int(rng.integers(n))); q={r:c for r,c in q.items() if abs(c)>1e-9}; n-=1
            val,c2,c=minimum(q,n); d=dict(ev='emp2',src=src,frm=cb.n,to=to,val=val,m=sum(r<(1<<n) for r in q if q[r]>0),hit=int(val is not None and val<-TOL),cut=int(val is None))
            if d['hit']: d.update(G=gj(c2.graph(c)),q=[[r,round(x,6)] for r,x in q.items()])
            log(**d)
def nextjob():
    for k in range(len(JOBS)):
        try: os.close(os.open(f'job_{k}.lock',os.O_CREAT|os.O_EXCL)); return k
        except FileExistsError: pass
def share():                                         # six-terminal failures found by all workers
    P=[]
    for w in range(NW):
        try: P+=[json.loads(l) for l in open(f'out_{w}.jsonl') if '"ev": "six"' in l and '"hit": 1' in l]
        except (OSError,ValueError): pass
    return [((g:=norm(r['G'])),r['Pmin'],r['kind'],r['hk']) for r in P]
def worker(w,seed,tctl,ttot,LIM):
    rng=np.random.default_rng([seed,w]); log=Log(w); t0=time.time(); pool=[]; best=[0]; tsh=0; job=(NW>8 or w==1); pub=[(norm(G),P) for G,P in PUBG]; log(ev='start')
    while time.time()-t0<ttot:
        try:
            el=time.time()-t0
            if el<tctl or rng.random()<.25 or (not pool and rng.random()<.5):
                q=control(rng,log,LIM,(6,) if el<tctl else (6,5))
                if q: pool.append(q); pool=pool[-60:]
            else:
                if w==0 and not os.path.exists('CONTROL_DONE'): open('CONTROL_DONE','w').write(summary('CONTROL'))
                if job and time.time()-t0<ttot-300:
                    j=nextjob()
                    if j is None: job=False
                    else: facetjob(j,log,min(2400,ttot-(time.time()-t0)-60)); continue
                if time.time()-tsh>900:
                    tsh=time.time(); a=share(); b=[p for p in a if p[3]>-TOL]; pool=([b[int(i)] for i in rng.permutation(len(b))[:40]]+[a[int(i)] for i in rng.permutation(len(a))[:40]]) or pool
                if (rng.random()<.15 or not pool) and pub: G,P=pub[int(rng.integers(len(pub)))]; five('published',G,P,rng,log,LIM,best)
                else: G,P,k,hk=pool[int(rng.integers(len(pool)))]; five('blind-K4' if hk<-TOL else 'blind-noK4',G,P,rng,log,LIM,best)
        except TimeoutError: log(ev='timeout')
        except Exception as e: log(ev='error',msg=traceback.format_exc()[-300:])
    log(ev='end')
def summary(tag):
    R=[]
    for w in range(NW):
        try:
            for l in open(f'out_{w}.jsonl'):
                try: R.append(json.loads(l))
                except ValueError: pass
        except OSError: pass
    out=[f'{tag} {time.time()-T0:.0f}s']; dr=sum(r['ev']=='draw' for r in R); to=sum(r['ev']=='timeout' for r in R); er=[r for r in R if r['ev']=='error']; out.append(f' draws without local failure {dr}, timeouts {to}, errors {len(er)} {er[-1]["msg"] if er else ""}')
    for k in 'AB':
        s=[r for r in R if r['ev']=='six' and r['kind']==k]; hh=[r for r in s if r['hit']]; mm={}
        for r in hh: mm[r['mmin']]=mm.get(r['mmin'],0)+1
        out.append(f' SIX control, starts {k}: {len(s)} local failures, {len(hh)} six-terminal failures; minimal regions {dict(sorted(mm.items()))}; no K4 pattern fails: {sum(r["hk"]>-TOL for r in hh)}')
    for src in ('blind-K4','blind-noK4','published'):
        s=[r for r in R if r['ev']=='five' and r['src']==src]; ok=[r for r in s if not r.get('to')]; t=np.array([r['th'] for r in s] or [0.]); c={}
        for x in t: x=round(float(x),2); c[x]=c.get(x,0)+1
        out.append(f' FIVE from {src}: {len(s)} removals ({len(s)-len(ok)} cut by time), {sum(r["hit"] for r in s)} failures, max theta {t.max():.4f}, common {sorted(c.items(),key=lambda q:-q[1])[:6]}, patterns {len({tuple(sorted(r["P5"])) for r in ok if "P5" in r})}')
    for n in (6,5):
        s=[r for r in R if r['ev']=='emp2' and r['to']==n]; out.append(f' EMPTIED search inequalities to {n} terminals: {len(s)} tested, {sum(r["hit"] for r in s)} failures, cut {sum(r["cut"] for r in s)}')
        s=[r for r in R if r['ev']=='empty' and r['n']==n]; out.append(f' EMPTIED facets, n={n} ({"control, must be violated" if n==6 else "five terminals"}): {len(s)} done, violated {sum(r["val"]<-TOL for r in s)}, proved valid to 1e-3 {sum(r["val"]>=-TOL and r["lo"]>-1e-3 for r in s)}, cut by time {sum(r.get("cut",0) for r in s)}, lower bounds {sorted(r["lo"] for r in s)[:5]}')
    return '\n'.join(out)
