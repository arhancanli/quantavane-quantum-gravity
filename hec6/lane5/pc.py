"""Lane 5 engine: poset cubes. Terminals A,B,t_0..t_{n-1} (no purifier singled out). Positive regions AX (X in P, any subset masks) and AB.
Nodes = labels (x_X)_X in P plus y (AB side): x monotone in X (minimal min cuts of nested regions are nested), x_empty=1 => y=1, x_T=0 => y=1.
So the cube 2^(m+1) shrinks to a median graph; Hasse edges suffice. Regions: index X (AX) for 0<=X<2^n, 2^n+Y for Y (index 2^n = empty, value 0).
extract(): max lam with S'(AX) <= D_X - lam on P, S'(AB) <= D_AB, S'(r) >= T_r - lam*sep. lam < g = failure, dual (z,b) = valid inequality.
S_th interpolates terminal v to an ordinary vertex (lane 2 homotopy). P grows on demand: any region the repaired graph violates is added."""
import ctypes,os,sys,time,itertools; import numpy as np, highspy
inf=highspy.kHighsInf; HERE=os.path.dirname(os.path.abspath(__file__)); L=ctypes.CDLL(os.path.join(HERE,'libmc.dylib')); SC=10**6; NORM=10.0; TOL=3e-4
ptr=lambda a,t:a.ctypes.data_as(ctypes.POINTER(t))
def mincuts(n,eu,ev,w,tn,mask):
    w=np.rint(np.maximum(w,0)*SC).astype(np.int64); k=len(mask); v=np.zeros(k,np.int64); a=np.zeros((k,n),np.uint8); b=np.zeros((k,n),np.uint8); eu=np.ascontiguousarray(eu,np.int32); ev=np.ascontiguousarray(ev,np.int32); tn=np.array(tn,np.int32); mask=np.ascontiguousarray(mask,np.uint32)
    L.mincuts(n,len(eu),ptr(eu,ctypes.c_int),ptr(ev,ctypes.c_int),ptr(w,ctypes.c_longlong),len(tn),ptr(tn,ctypes.c_int),k,ptr(mask,ctypes.c_uint32),ptr(v,ctypes.c_longlong),ptr(a,ctypes.c_uint8),ptr(b,ctypes.c_uint8)); return v/SC,a.astype(bool),b.astype(bool)
def regmask(n): X=np.arange(1<<n); return np.concatenate([1|X<<2,X<<2]).astype(np.uint32)      # A = bit0, B = bit1
def newlp():
    h=highspy.Highs()
    for k,x in (('output_flag',False),('threads',1),('primal_feasibility_tolerance',1e-8),('dual_feasibility_tolerance',1e-8),('time_limit',30.0),('simplex_iteration_limit',1500)): h.setOptionValue(k,x)
    return h
CACHE={}; CMAX=4; BAD=40          # small on purpose: the machine is short of memory
def cube(n,Pset,cap=900):
    key=(n,tuple(sorted(Pset)))
    if key not in CACHE:
        if len(CACHE)>=CMAX: CACHE.pop(next(iter(CACHE)))
        CACHE[key]=Cube(n,key[1],cap)
    return CACHE[key]
class TooBig(Exception): pass
class Cube:
    def __init__(s,n,Ps,cap):
        s.n=n; s.P=list(Ps); m=s.m=len(Ps); F=(1<<n)-1; up=[sum(1<<j for j in range(m) if Ps[i]&Ps[j]==Ps[i]) for i in range(m)]; Ls={0}; fr=[0]
        while fr:
            nx=[]
            for l in fr:
                for u in up:
                    if l|u not in Ls: Ls.add(l|u); nx.append(l|u)
            if len(Ls)*2>cap: raise TooBig
            fr=nx
        ie=s.P.index(0) if 0 in s.P else None; it=s.P.index(F) if F in s.P else None; nd=[l|y<<m for l in sorted(Ls) for y in (0,1) if y or not((ie is not None and l>>ie&1) or (it is not None and not l>>it&1))]
        s.lab=nd; s.ix={l:i for i,l in enumerate(nd)}; s.nv=len(nd); E=[(i,s.ix[l|1<<d],d) for i,l in enumerate(nd) for d in range(m+1) if not l>>d&1 and l|1<<d in s.ix]
        s.eu,s.ev,s.dr=map(np.array,zip(*E)); s.M=len(E); s.eix={}; [s.eix.__setitem__((a,b),k) or s.eix.__setitem__((b,a),k) for k,(a,b,_) in enumerate(E)]
        s.ie=ie; s.it=it; s.tn=[s.ix[(1<<m+1)-1],s.ix[1<<m]]+[s.ix[sum(1<<i for i in range(m) if s.P[i]>>t&1)] for t in range(n)]
        s.mask=regmask(n); s.nr=2<<n; s.sep=(np.arange(s.nr)<(1<<n))*1.0; s.h=None
    def S(s,c,idx=None):
        idx=np.arange(s.nr) if idx is None else idx; k=c>1e-9; v,a,b=mincuts(s.nv,s.eu[k],s.ev[k],c[k],s.tn,s.mask[idx]); return v,a,b
    def D(s,c): return np.array([c[s.dr==i].sum() for i in range(s.m+1)])
    def embed(s,G,rng):                              # contract any graph (nv,eu,ev,w,tn) by its minimal min cuts for P and AB
        nv,eu,ev,w,tn=G; v,a,b=mincuts(nv,eu,ev,w,tn,np.concatenate([s.mask[s.P],[3]]).astype(np.uint32)); lab=[0]*nv
        for i in range(s.m+1):
            for u in np.nonzero(a[i])[0]: lab[u]|=1<<i
        for u in range(nv):
            if s.it is not None and not lab[u]>>s.it&1: lab[u]|=1<<s.m
        c=np.zeros(s.M)
        for x,y,z in zip(eu,ev,w):
            p,q=lab[x],lab[y]
            while p!=q:
                ds=[d for d in range(s.m+1) if (p^q)>>d&1 and p^(1<<d) in s.ix]; d=ds[int(rng.integers(len(ds)))]; c[s.eix[s.ix[p],s.ix[p^(1<<d)]]]+=z; p^=1<<d
        return c
    def graph(s,c): k=c>1e-9; return s.nv,s.eu[k],s.ev[k],c[k],s.tn
    def cross(s,A): return A[:,s.eu]!=A[:,s.ev]
    def _add(s,idx,sides,T):
        new=[]
        for i,z in zip(idx,sides):
            k=(int(i),z.tobytes())
            if k not in s.seen: s.seen.add(k); new.append((int(i),z))
        if not new: return 0
        X=s.cross(np.array([z for _,z in new])); st=[];ind=[];n=0
        for (i,z),x in zip(new,X): k=np.nonzero(x)[0]; k=np.append(k,s.M) if s.sep[i] else k; st.append(n); n+=len(k); ind.append(k); s.rr.append(i); s.sd.append(z)
        s.h.addRows(len(new),T[[i for i,_ in new]].astype(float),np.full(len(new),inf),n,np.array(st,np.int32),np.concatenate(ind).astype(np.int32),np.ones(n)); return len(new)
    def extract(s,c,T,D,g,maxit=250,tend=None,old=None):
        T=np.maximum(T-1e-5,0)                       # safe side: rounding of the integer min cuts must not create a failure
        """max lam (capped at g*(1+1e-3)+1e-3... returns lam-g, z, b, x, active cuts)"""
        M=s.M
        if s.h is None or len(s.rr)>1500:
            h=s.h=newlp(); [h.addVar(0,inf) for _ in range(M)]; h.addVar(-inf,inf); h.changeColCost(M,-1.0)
            for i in range(s.m+1): k=np.nonzero(s.dr==i)[0]; k=np.append(k,M) if i<s.m else k; h.addRow(-inf,0.0,len(k),k.astype(np.int32),np.ones(len(k)))
            s.rr=[]; s.sd=[]; s.seen=set(); s._add(np.arange(1),[np.eye(s.nv,dtype=bool)[s.tn[0]]],T)
        h=s.h; h.changeColCost(M,-1.0); h.changeColBounds(M,-inf,g+.05)
        for i in range(s.m+1): h.changeRowBounds(i,-inf,float(D[i]))
        nr=len(s.rr); h.changeRowsBounds(nr,np.arange(s.m+1,s.m+1+nr,dtype=np.int32),T[np.array(s.rr)].astype(float),np.full(nr,inf))
        s.T0=T
        if nr<60: s.start(c,T); s.warm(old,T) if old is not None else 0
        xin=np.append(c,0.0); done=False                                  # in-out: xin is always feasible
        for it in range(maxit):
            h.run(); s.ok(h); xo=np.array(h.getSolution().col_value); lam=xo[M]; gap=lam-xin[M]
            if gap<TOL/10 or (lam<g-TOL and gap<.02*(g-lam)): break
            for al in (.4,.1,0.0):
                x=al*xin+(1-al)*xo; V,a,b=s.S(x[:M]); vi=T-V-x[M]*s.sep; vi[1<<s.n]=0; bad=np.nonzero(vi>TOL/20)[0]
                if len(bad): break
                xin=x
                if al==0: done=True
            if done: break
            if len(bad)>BAD: bad=bad[np.argsort(-vi[bad])[:BAD]]
            if len(s.rr)>max(900,4*M): s.purge(xo,T)
            if s._add(np.concatenate([bad,bad]),np.concatenate([a[bad],b[bad]]),T)==0: break
            if tend and time.time()>tend: raise TimeoutError
        x=xin
        s.its=it+1; du=np.array(h.getSolution().row_dual); z=np.abs(du[:s.m+1]); y=np.abs(du[s.m+1:]); b=np.zeros(s.nr); np.add.at(b,np.array(s.rr),y); b[b<1e-9]=0
        ac=[(s.rr[i],s.sd[i]) for i in np.nonzero(y>1e-9)[0]]; return lam-g,z,b,x[:M],ac
    def start(s,c,T):
        F=1<<s.n; k=np.array([0,F-1]+s.P+[i for i in np.argsort(-T)[:40]]); k=k[T[k]>1e-7]; _,a,b=s.S(c,k); s._add(k,a,T); s._add(k,b,T)
    def warm(s,old,T):                               # near-tight cuts of a cube with fewer regions, pulled back along the projection
        if not getattr(old,'rr',None) or any(X not in s.P for X in old.P): return
        pos=[s.P.index(X) for X in old.P]+[s.m]; pr=[]
        for l in s.lab:
            q=sum(1<<i for i,p in enumerate(pos) if l>>p&1)
            if q not in old.ix: return
            pr.append(old.ix[q])
        rv=np.array(old.h.getSolution().row_value)[old.m+1:]; T0=np.array([old.T0[r] for r in old.rr])
        if len(rv)!=len(T0): return
        k=np.argsort(rv-T0)[:max(250,s.M)]; k=[int(i) for i in k if rv[i]-T0[i]<1e-3]; pr=np.array(pr); s._add([old.rr[i] for i in k],[old.sd[i][pr] for i in k],T)
    def purge(s,x,T):                                # drop rows with clear slack
        rv=np.array(s.h.getSolution().row_value)[s.m+1:]; sl=rv-T[np.array(s.rr)]; k=np.nonzero(sl>max(.02,float(np.median(sl))))[0]
        if len(k)<100: return
        s.h.deleteRows(len(k),(k+s.m+1).astype(np.int32)); kk=set(k.tolist()); s.rr=[r for i,r in enumerate(s.rr) if i not in kk]; s.sd=[r for i,r in enumerate(s.sd) if i not in kk]; s.seen={(r,z.tobytes()) for r,z in zip(s.rr,s.sd)}
    def ok(s,h):                                     # never read a failed solve
        if h.getModelStatus()==highspy.HighsModelStatus.kOptimal: return
        s.redo=getattr(s,'redo',0)+1                                       # cycling after a warm start: interior point with crossover from scratch, then a long simplex
        for so in ('ipm','simplex'):
            h.clearSolver(); h.setOptionValue('solver',so); h.setOptionValue('simplex_iteration_limit',50000); h.run()
            if h.getModelStatus()==highspy.HighsModelStatus.kOptimal: break
        h.setOptionValue('solver','choose'); h.setOptionValue('simplex_iteration_limit',1500)
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: s.h=None; raise RuntimeError('LP '+str(h.getModelStatus()))
    def full(s,z,b): zz=z.copy(); zz[s.m]+=.5; bb=b.copy(); bb[0]+=.5; bb[(1<<s.n)-1]+=.5; return zz,bb
    def worst(s,zz,bb,v,th,ac=(),reward=None,maxit=150,tend=None,c0=None):
        """graph (sum of weights NORM) minimising zz.D - bb.S_th"""
        M=s.M; mate=np.arange(s.nr)^(1<<v if v is not None else 0); th=0 if v is None else th; h=newlp(); [h.addVar(0,inf) for _ in range(M)]
        h.changeColsCost(M,np.arange(M,dtype=np.int32),(zz[s.dr]-(reward if reward is not None else 0)).astype(float)); var=[]
        def nv(rs,co): h.addVar(0,inf); h.changeColCost(M+len(var),-float(co)); var.append([int(r) for r in rs])
        grp={}; e0=1<<s.n
        for r in np.nonzero(bb>0)[0]:
            if th<1: nv([r],(1-th)*bb[r])
            if th>0 and mate[r]!=e0: k=min(r,mate[r]); grp[k]=grp.get(k,0)+bb[r]
        for k,w in grp.items(): nv([k,mate[k]],th*w)
        h.addRow(-inf,NORM,M,np.arange(M,dtype=np.int32),np.ones(M)); where={}
        for j,rs in enumerate(var):
            for r in rs: where.setdefault(r,[]).append(j)
        need=np.array(sorted(where)); seen=set()
        def add(idx,sides):
            new=[]
            for i,z in zip(idx,sides):
                for j in where.get(int(i),()):
                    k=(j,z.tobytes())
                    if k not in seen: seen.add(k); new.append((j,z))
            if not new: return 0
            X=s.cross(np.array([z for _,z in new])); st=[];ind=[];val=[];n=0
            for (j,z),x in zip(new,X): k=np.append(np.nonzero(x)[0],M+j); st.append(n); n+=len(k); ind.append(k); val.append(np.append(-np.ones(len(k)-1),1.0))
            h.addRows(len(new),np.full(len(new),-inf),np.zeros(len(new)),n,np.array(st,np.int32),np.concatenate(ind).astype(np.int32),np.concatenate(val)); return len(new)
        only=lambda i:[s.tn[k] for k in range(s.n+2) if s.mask[i]>>k&1]
        for r in need: z=np.zeros(s.nv,bool); z[only(r)]=True; y=np.ones(s.nv,bool); y[[t for k,t in enumerate(s.tn) if not s.mask[r]>>k&1]]=False; add([r,r],[z,y])
        if len(ac): add([i for i,_ in ac],[z for _,z in ac])
        if v is not None and len(ac): add([int(mate[i]) for i,_ in ac if mate[i]!=e0],[s.flip(z,v) for i,z in ac if mate[i]!=e0])
        cost=np.array(zz[s.dr]-(reward if reward is not None else 0),float); cj=np.array([0.0]*len(var)); pos={int(r):i for i,r in enumerate(need)}; vw=[]
        for r in np.nonzero(bb>0)[0]:
            if th<1: vw.append((1-th)*bb[r])
        vw+=[th*w for w in grp.values()]; vw=np.array(vw)
        def ev(c): V,a,b=s.S(c,need); return cost@c-sum(w*min(V[pos[r]] for r in rs) for w,rs in zip(vw,var)),V,a,b
        cin=np.zeros(M) if c0 is None else c0.copy(); vin=0.0 if c0 is None else ev(cin)[0]
        if vin>0: cin=np.zeros(M); vin=0.0
        for it in range(maxit):
            h.run(); s.ok(h); x=np.array(h.getSolution().col_value); co=np.maximum(x[:M],0); lo=h.getInfo().objective_function_value; s.bnd=(round(lo,6),round(float(vin),6),it)
            if vin-lo<max(TOL/10,.01*abs(vin)): break
            if vin>=0: cav=co if it==0 else .8*cav+.2*co          # no violation known yet: smooth around the running mean instead
            cen=cin if vin<0 else cav; ev_V=s.S(cen,need)[0]; tin=np.array([min(ev_V[pos[r]] for r in rs) for rs in var])
            for al in ((.4,.1,0.0) if vin<0 else (.8,.4,0.0)):
                c=al*cen+(1-al)*co; tx=al*tin+(1-al)*x[M:]; val,V,a,b=ev(c)
                if val<vin: best_c,vin=c,val; upd=True
                else: upd=False
                bad=[i for i,r in enumerate(need) if any(V[i]<tx[j]-TOL/20 for j in where[int(r)])]
                if upd: cin=best_c
                if bad: break
            if not bad: break
            if add(np.concatenate([need[bad],need[bad]]),np.concatenate([a[bad],b[bad]]))==0: break
            if tend and time.time()>tend: raise TimeoutError
        c=cin
        s.its=it+1; return c
    def flip(s,z,v): z=z.copy(); z[s.tn[v+2]]^=True; return z
def Sth(S,n,v,th):
    if v is None: return S
    mate=np.arange(len(S))^(1<<v); m=np.minimum(S,S[mate]); return (1-th)*S+th*m
def problem(cb,c,v,th): S,_,_=cb.S(c); T=Sth(S,cb.n,v,th); D=cb.D(c); g=(T[0]+T[(1<<cb.n)-1]-D[cb.m])/2; return S,T,D,g
def decide(G,n,v,th,P0,rng,grow=6,cap=700,tend=None,info=None):
    """extract with regions grown on demand. returns (h, cube, c, zz, bb, ac) ; h<-TOL failure; 'closed' if no region outside P is violated"""
    P=list(P0); add=0; old=None
    while True:
        cb=cube(n,P,cap); c=cb.embed(G,rng); S,T,D,g=problem(cb,c,v,th); h,z,b,x,ac=cb.extract(c,T,D,g,tend=tend,old=old); old=cb; zz,bb=cb.full(z,b)
        if info is not None: info.append((len(P),cb.nv,cb.its,round(h,5)))
        if h<-TOL or add>=grow: return h,cb,c,zz,bb,ac,'fail' if h<-TOL else 'grown'
        SG,_,_=mincuts(G[0],G[1],G[2],G[3],G[4],cb.mask); V,_,_=cb.S(x); F=1<<n; ub=SG[:F]; exc=V[:F]-(ub-g); exc[P]=-1; bad=np.argsort(-exc)[:6]; bad=[int(i) for i in bad if exc[i]>TOL]
        if not bad: return h,cb,c,zz,bb,ac,'closed'
        ok=False
        for X in ([bad[0]] if rng.random()<.6 else [bad[int(rng.integers(len(bad)))]]):
            try: cube(n,P+[X],cap); P.append(X); add+=1; ok=True
            except TooBig: pass
        if not ok: return h,cb,c,zz,bb,ac,'big'
def prune(cb,c,zz,v,th,rng,tend=None):
    P=[cb.P[i] for i in range(cb.m) if zz[i]>1e-7]
    if len(P)==cb.m: return None
    cb2=cube(cb.n,P); c2=cb2.embed(cb.graph(c),rng); S,T,D,g=problem(cb2,c2,v,th); h,z,b,x,ac=cb2.extract(c2,T,D,g,tend=tend); zz,bb=cb2.full(z,b); return h,cb2,c2,zz,bb,ac

dropbit=lambda X,v:(X&((1<<v)-1))|((X>>(v+1))<<v)
def drop(G,v): t=list(G[4]); del t[v+2]; return G[:4]+(t,)
def uniq(P): return list(dict.fromkeys(P))
def remove(G,n,v,P0,rng,rounds=14,kicks=3,grow=3,cap=500,tend=None,log=None):
    """terminal v -> ordinary vertex. returns (graph with n-1 terminals or None, best theta, regions P in use)"""
    fin=lambda cb,c:(drop(cb.graph(c),v),1.0,uniq([dropbit(X,v) for X in cb.P]))
    r=decide(G,n,v,1.0,P0,rng,grow=1,cap=cap,tend=tend)
    if r[0]<-TOL: return fin(r[1],r[2])
    r=decide(G,n,v,0.0,P0,rng,grow=grow,cap=cap,tend=tend)
    if r[0]>-TOL: return None,-1,P0
    best=0; kick=0; thc=0.0; P=r[1].P
    for k in range(rounds):
        q=prune(r[1],r[2],r[3],v,thc,rng,tend) if r[1].nv>60 else None
        h,cb,c,zz,bb,ac=q if q and q[0]<TOL else r[:6]
        def lin(c): S=cb.S(c)[0]; d=zz@cb.D(c); return d-bb@S,d-bb@Sth(S,cb.n,v,1.0)
        h0,h1=lin(c); th=1.0 if h1<-TOL else h0/(h0-h1) if h0<0 else thc
        if th>=1: return fin(cb,c)
        gain=th-best; best=max(best,th); tt=th
        if gain<.01 and k>0:
            kick+=1
            if kick>kicks: break
            tt=th*rng.uniform(.5,.97); c=cb.worst(zz,bb,v,tt,ac,reward=.003*rng.random(cb.M)*(rng.random(cb.M)<.4),tend=tend,c0=c)
        else: c=cb.worst(zz,bb,v,th,ac,tend=tend,c0=c)
        h0,h1=lin(c); t2=1.0 if h1<-TOL else h0/(h0-h1) if h0<0 else tt; thc=min(max(t2,tt),1.0); P=cb.P
        if log is not None: log.append((round(th,3),round(t2,3),cb.m,cb.nv))
        r=decide(cb.graph(c),n,v,thc,P,rng,grow=grow,cap=cap,tend=tend)
        if thc>=1 and r[0]<-TOL: return fin(r[1],r[2])
    return None,best,P
