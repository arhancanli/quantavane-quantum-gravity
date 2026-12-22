"""Decide S' = S - g b_AB by growing the list of upper-bounded (LHS) regions. Terminals: 0=A,1=B,2..=T. Regions = bitmasks not containing B.
Types = labels over the current list (nesting, disjoint and co-disjoint rules). Infeasible at any stage => S' NOT realisable (numerical certificate)."""
import numpy as np, highspy, itertools, time
from fm import cuts
def region_list(t):
    full=(1<<(t+2))-1; return [r for r in range(1,full+1) if not r>>1&1]
def S_of(W,term,t):
    R=region_list(t); v,sd=cuts(W,term,R); return dict(zip(R,v)),dict(zip(R,sd))
def types(Ls,t,limit=560):
    full=(1<<(t+2))-1; L=len(Ls); sub=[];dis=[];co=[]
    for i in range(L):
        for j in range(L):
            if i!=j:
                if Ls[i]&Ls[j]==Ls[i]: sub.append((i,j))
                if i<j and Ls[i]&Ls[j]==0: dis.append((i,j))
                if i<j and (Ls[i]|Ls[j])==full: co.append((i,j))
    out=[()]
    for k in range(L):
        new=[]
        for x in out:
            for b in (0,1):
                y=x+(b,); ok=True
                for i in range(k):
                    bi=y[i]
                    if Ls[i]&Ls[k]==Ls[i] and bi>b or Ls[i]&Ls[k]==Ls[k] and b>bi or Ls[i]&Ls[k]==0 and bi and b or (Ls[i]|Ls[k])==full and not bi and not b: ok=False;break
                if ok: new.append(y)
        out=new
        if len(out)>limit*3: return None
    return out if len(out)<=limit else None
class Stage:
    def __init__(s,Ls,t):
        s.Ls=Ls; ty=types(Ls,t); s.ok=ty is not None
        if not s.ok: return
        s.t=t; s.lab=np.array(ty,np.int8); s.id={x:i for i,x in enumerate(ty)}
        want=[tuple(int(r>>k&1) for r in Ls) for k in range(t+2)]; s.ok=all(x in s.id for x in want) and len(set(want))==t+2
        if not s.ok: return
        s.term=[s.id[x] for x in want]; n=len(ty); s.n=n
        # geodesic-minimal pairs: no other type in the interval
        A=s.lab.astype(np.int16); D=(A[:,None,:]!=A[None,:,:]).sum(2); E=[]
        for i in range(n):
            for j in range(i+1,n):
                d=D[i,j]
                if d==1: E.append((i,j)); continue
                if not ((D[i]+D[j]==d)&(D[i]>0)&(D[j]>0)).any(): E.append((i,j))
        s.E=np.array(E)
def decide(S,t,Ls0,tol=1e-6,maxstage=14,tlimit=60,verbose=False):
    full=(1<<(t+2))-1; A=1;B=full-2; AB=full&~3  # complement of AB, i.e. T
    g=(S[1]+S[B|0 if False else (full&~2)&~0 if False else full&~2]-S[AB])/2   # S_B = S(complement of B)
    R=list(S); T={r:S[r]-(g if (r&1) else 0) for r in R}
    Ls=sorted(set(Ls0)); t0=time.time()
    for st in range(maxstage):
        P=Stage(Ls,t)
        if not P.ok:
            # terminals not separated yet: add regions
            if types(Ls,t) is None: return 'toolarge',None,Ls,None
            Ls=sorted(set(Ls)|{1<<k for k in range(2,t+2)}) if not all((1<<k) in Ls for k in range(2,t+2)) else Ls
            P=Stage(Ls,t)
            if not P.ok: return 'badtypes',None,Ls,None
        M=len(P.E); h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
        for e in range(M): h.addVar(0,inf)
        h.addVar(0,inf); h.changeColCost(M,1.0)
        def add(lo,hi,side,slack):
            idx=np.nonzero(side[P.E[:,0]]!=side[P.E[:,1]])[0].astype(np.int32); co=np.ones(len(idx))
            if slack: idx=np.append(idx,M).astype(np.int32); co=np.ones(len(idx))
            h.addRow(lo,hi,len(idx),idx,co)
        for i,r in enumerate(Ls): add(-inf,float(T[r]),P.lab[:,i],False); add(float(T[r]),inf,P.lab[:,i],True)
        while True:
            h.run(); x=np.array(h.getSolution().col_value); z=x[M]; W=np.zeros((P.n,P.n)); W[P.E[:,0],P.E[:,1]]=np.maximum(x[:M],0); W=W+W.T
            v,sd=cuts(W,P.term,R); new=0
            for k,r in enumerate(R):
                if v[k]+z<T[r]-10*tol: add(float(T[r]),inf,sd[k],True); new+=1
            if not new or time.time()-t0>tlimit: break
        if new: return 'timeout',z/g,Ls,None
        if z>1e-4*g: return 'NOT',z/g,Ls,P
        over=[(v[k]-T[r],r) for k,r in enumerate(R) if v[k]>T[r]+1e-4]
        if verbose: print('stage',st,'L',len(Ls),'types',P.n,'edges',M,'over',len(over),round(time.time()-t0,1))
        if not over: return 'YES',0,Ls,(P,x[:M])
        over.sort(reverse=True); Ls=sorted(set(Ls)|{r for _,r in over[:3]})
    return 'maxstage',None,Ls,None
