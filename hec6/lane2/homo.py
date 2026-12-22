"""Homotopy search for QG1 failures. Start: a failing LOCAL pattern inside K (blind draw on the 4-cube, lane1/pat.py type), where every
boundary vertex has its own terminal.  Some of these are the REAL terminals (given labels), the rest are VIRTUAL.  Virtual terminals are
turned into ordinary vertices one at a time through S_th(r,s) = (1-th) S(r,s) + th min_s' S(r,s'), s = side of the virtual one, th 0 -> 1.
h_th(e',c) = zz.D(c) - bb.S_th(c) is linear in c-side and in e'-side, so th can only grow (Dinkelbach steps). th=1 with h<0: removed."""
import sys,time,itertools; import numpy as np; from plat import E,Ei,Ej,DIR,M,IX,crossing,newlp,inf,L,P,SC,ctypes,lab
def mcut(c,src,snk):
    w=np.rint(np.maximum(c,0)*SC).astype(np.int64); n=len(src); v=np.zeros(n,np.int64); a=np.zeros(n,np.uint32); b=np.zeros(n,np.uint32)
    L.mincuts(P(w,ctypes.c_longlong),n,P(np.ascontiguousarray(src),ctypes.c_uint32),P(np.ascontiguousarray(snk),ctypes.c_uint32),P(v,ctypes.c_longlong),P(a,ctypes.c_uint32),P(b,ctypes.c_uint32)); return v/SC,a,b
class Stage:
    """terminals A,B,keep...; purifier = keep[-1]; v = vertex being removed (or None). region index: bit0 A, bit1 B, then keep[:-1], top bit v"""
    def __init__(s,keep,v=None):
        s.keep=list(keep); s.v=v; pos=[31,16]+s.keep[:-1]+([v] if v is not None else []); s.k=len(pos); n=1<<s.k; r=np.arange(1,n); a=np.zeros(n-1,np.uint32)
        full=sum(1<<p for p in pos)+(1<<s.keep[-1])
        for i,p in enumerate(pos): a|=((r>>i&1)<<p).astype(np.uint32)
        s.r=r; s.src=a; s.snk=(np.uint32(full)^a); s.sep=((r&1)!=(r>>1&1))*1.0; s.nr=n-1
        if v is not None:
            top=1<<(s.k-1); s.mate=(r^top)-1; s.mate[top-1]=top-1            # region {v} alone pairs with the empty region (value 0): handled below
            s.iv=top-1
        s.h=None
    def S(s,c): return mcut(c,s.src,s.snk)
    def Sth(s,S,th):
        if s.v is None: return S
        m=np.minimum(S,S[s.mate]); m[s.iv]=0; return (1-th)*S+th*m
    def extract(s,c,th,S=None,tol=1e-6,maxit=200,noise=0,rng=None):
        S=s.S(c)[0] if S is None else S; T=s.Sth(S,th); D=np.array([c[DIR==i].sum() for i in range(5)]); g=(T[0]+T[1]-D[4])/2
        if noise: T=T*(1-noise*rng.random(s.nr)*(s.r>3))
        if s.h is None or len(s.rr)>5000:
            h=newlp(); [h.addVar(0,inf) for _ in range(M)]; h.addVar(-inf,inf); h.changeColCost(M,-1.0)
            for i in range(5): k=np.nonzero(DIR==i)[0]; k=np.append(k,M) if i<4 else k; h.addRow(-inf,0.0,len(k),k.astype(np.int32),np.ones(len(k)))
            s.h=h; s.rr=[]; s.seen=set(); j=np.arange(s.nr) if s.nr<300 else np.array([0,1,2]); s._add(j,s.src[j],T); s._add(j,~s.snk[j],T)
        h=s.h
        for i in range(5): h.changeRowBounds(i,-inf,float(D[i]))
        nr=len(s.rr); h.changeRowsBounds(nr,np.arange(5,5+nr,dtype=np.int32),T[np.array(s.rr)],np.full(nr,inf))
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); lam=x[M]; V,a,b=mcut(x[:M],s.src,s.snk); vi=T-V-lam*s.sep; bad=np.nonzero(vi>tol)[0]
            if len(bad)>60: bad=bad[np.argsort(-vi[bad])[:60]]
            if len(bad)==0 or s._add(np.concatenate([bad,bad]),np.concatenate([a[bad],b[bad]]),T)==0: break
        du=np.array(h.getSolution().row_dual); z=np.abs(du[:5]); b=np.zeros(s.nr); np.add.at(b,np.array(s.rr),np.abs(du[5:])); b[b<1e-9]=0
        return lam-g,z,b
    def _add(s,idx,masks,T):
        new=[]
        for i,z in zip(idx,masks):
            k=(int(i),int(z))
            if k not in s.seen: s.seen.add(k); new.append(k)
        if not new: return 0
        X=crossing([z for _,z in new]); st=[]; ind=[]; n=0
        for (i,z),x in zip(new,X): k=np.nonzero(x)[0]; k=np.append(k,M) if s.sep[i] else k; st.append(n); n+=len(k); ind.append(k); s.rr.append(i)
        s.h.addRows(len(new),T[[i for i,_ in new]].astype(float),np.full(len(new),inf),n,np.array(st,dtype=np.int32),np.concatenate(ind).astype(np.int32),np.ones(n)); return len(new)
    def full(s,z,b): zz=z.copy(); zz[4]+=.5; bb=b.copy(); bb[0]+=.5; bb[1]+=.5; return zz,bb
    def h01(s,c,z,b,S=None):
        S=s.S(c)[0] if S is None else S; zz,bb=s.full(z,b); d=zz[DIR]@c; return d-bb@s.Sth(S,0),d-bb@s.Sth(S,1)
    def worst(s,z,b,th,reward=None,tol=1e-6,maxit=200):
        zz,bb=s.full(z,b); R=np.nonzero(bb>0)[0]; grp={}; cols=[]     # one variable per (region at th=0 part) and per pair (min part)
        if s.v is None: th=0
        h=newlp(); [h.addVar(0,inf) for _ in range(M)]; h.changeColsCost(M,np.arange(M,dtype=np.int32),(zz[DIR]-(reward if reward is not None else 0)).astype(float)); var=[]   # var: (regions list)
        def newvar(regs,cost): h.addVar(0,inf); h.changeColCost(M+len(var),-float(cost)); var.append(list(regs))
        for r in R:
            if th<1: newvar([r],(1-th)*bb[r])
            if th>0:
                if r==s.iv: continue
                key=min(r,s.mate[r]); grp[key]=grp.get(key,0)+bb[r]
        for key,w in grp.items(): newvar([key,s.mate[key]] if s.mate[key]!=key else [key],th*w)
        h.addRow(-inf,1.0,M,np.arange(M,dtype=np.int32),np.ones(M)); need=np.array(sorted({r for v in var for r in v})); where={}
        for j,v in enumerate(var):
            for r in v: where.setdefault(int(r),[]).append(j)
        seen=set()
        def add(idx,masks):
            new=[]
            for i,m in zip(idx,masks):
                for j in where[int(i)]:
                    if (j,int(m)) not in seen: seen.add((j,int(m))); new.append((j,int(m)))
            if not new: return 0
            X=crossing([m for _,m in new]); st=[]; ind=[]; val=[]; n=0
            for (j,m),x in zip(new,X): k=np.append(np.nonzero(x)[0],M+j); st.append(n); n+=len(k); ind.append(k); val.append(np.append(-np.ones(len(k)-1),1.0))
            h.addRows(len(new),np.full(len(new),-inf),np.zeros(len(new)),n,np.array(st,dtype=np.int32),np.concatenate(ind).astype(np.int32),np.concatenate(val)); return len(new)
        add(need,s.src[need]); add(need,~s.snk[need])
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); c=x[:M]; V,a,b2=mcut(c,s.src[need],s.snk[need]); vv=dict(zip(need.tolist(),V)); bad=[i for i,r in enumerate(need) if any(vv[int(r)]<x[M+j]-tol for j in where[int(r)])]
            if not bad or add(np.concatenate([need[bad],need[bad]]),np.concatenate([a[bad],b2[bad]]))==0: break
        return c
TOL=2e-5
def remove(keep,v,c,rng,rounds=25,kicks=3,log=None):
    """turn virtual v into an ordinary vertex. returns (c or None, best theta)"""
    s=Stage(keep,v); thc=0.0; h,z,b=s.extract(c,1.0)
    if h<-TOL: return c,1.0
    h,z,b=s.extract(c,0.0)
    if h>-TOL: return None,-1
    best=0; kick=0
    for k in range(rounds):
        h0,h1=s.h01(c,z,b); th=1.0 if h1<-TOL else h0/(h0-h1) if h0<0 else 0
        if th>=1: return c,1.0
        gain=th-best; best=max(best,th)
        if gain<.01 and k>1:
            kick+=1
            if kick>kicks: break
            tt=th*rng.uniform(.5,.95); c=s.worst(z,b,tt,reward=.003*rng.random(M)*(rng.random(M)<.5))
        else: tt=th; c=s.worst(z,b,tt)
        S=s.S(c)[0]; h,z2,b2=s.extract(c,1.0,S)
        if h<-TOL: return c,1.0
        h0,h1=s.h01(c,z,b,S); t2=h0/(h0-h1) if h0<0 and h1>h0 else (1.0 if h0<0 else 0); h,z2,b2=s.extract(c,min(max(t2,tt),1.0),S)
        if h<=TOL: z,b=z2,b2
        else: h,z,b=s.extract(c,.5*tt,S)
        if h>TOL: break
        if log is not None: log.append((round(th,3),round(t2,3)))
    return None,best
# --- local patterns
pc=lambda x:bin(x).count('1'); L1=[1,2,4,8]; L2=[3,5,6,9,10,12]; L3=[7,11,13,14]
def local(rng,W=None):
    """blind draw: W = random subset of two adjacent levels (or theta), weights small integers on comparable pairs"""
    if W is None:
        u=rng.random(); W=L2+L3 if u<.35 else L1+L2 if u<.7 else [1,2,4,8,9,10,12,7] if u<.8 else [15-x for x in (1,2,4,8,9,10,12,7)]
        if u<.7 and rng.random()<.5: W=[x for x in W if x!=W[rng.integers(len(W))]] if rng.random()<.5 else W
    c=np.zeros(M)
    def path(a,b,w):
        ps=list(itertools.permutations([i for i in range(4) if (a^b)>>i&1]))
        for p in ps:
            z=a
            for i in p: y=z^(1<<i); c[IX[(16|min(y,z),16|max(y,z))]]+=w/len(ps); z=y
    comp=[(x,y) for x in W for y in W if x!=y and x&y==x and (pc(y)-pc(x)==1 or True)]; a=dict(zip(W,[0]*len(W)))
    hi={y for _,y in comp}; lo={x for x,_ in comp}
    for x,y in comp: path(y,x,1.0)
    ah,al,bh,bl=rng.integers(1,4),rng.integers(0,3),rng.integers(1,4),rng.integers(0,3); wu,wv=rng.integers(1,3),rng.integers(1,3)
    for y in hi: path(15,y,float(ah if sum(q==y for _,q in comp)>=3 else al)); c[IX[(y,16|y)]]+=wu
    for x in lo: path(x,0,float(bh if sum(q==x for q,_ in comp)>=3 else bl)); c[IX[(x,16|x)]]+=wv
    return c/c.sum(),W
def run(real,rng,verbose=False,W=None):
    """one blind start. returns dict(status, theta path)"""
    c,W=local(rng,W); virt=[x for x in W if x not in real]; allp=virt+list(real)
    base=[x for x in W if x in real] or [real[-1]]; keep0=[x for x in virt]+base        # real labels not on W are isolated now; they join when needed
    s=Stage(keep0); h,z,b=s.extract(c,0)
    if h>-TOL: return dict(st='nolocal',W=W)
    virt=list(rng.permutation(virt)); tr=[]
    keep=list(virt)+list(real)
    for i,v in enumerate(virt):
        k=[int(x) for x in virt[i+1:]]+list(real); lg=[]; c2,th=remove(k,int(v),c,rng,log=lg); tr.append((int(v),round(float(th),3)))
        if c2 is None: return dict(st='stuck',W=W,left=len(virt)-i,tr=tr,lg=lg)
        c=c2
    s=Stage(list(real)); h,z,b=s.extract(c,0); return dict(st='HIT' if h<-TOL else 'lost',W=W,h=h,c=c,z=z,b=b,tr=tr)
if __name__=='__main__':
    real=eval(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); sec=float(sys.argv[3]); t0=time.time(); cnt={}; k=0
    while time.time()-t0<sec:
        r=run(real,rng); k+=1; cnt[r['st']]=cnt.get(r['st'],0)+1
        if r['st']!='nolocal' : print(k,r['st'],len(r['W']),r.get('tr'),r.get('lg',[])[-3:],f'{time.time()-t0:.0f}s',flush=True)
    print('RESULT',real,cnt,f'{time.time()-t0:.0f}s')
