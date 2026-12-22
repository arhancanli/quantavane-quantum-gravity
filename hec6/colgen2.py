"""colgen with warm starts: cuts and the feasible point carry over between rounds, unused vertices are dropped, duals are taken near the optimum."""
import sys,time,json,random; import numpy as np, highspy, scipy.sparse as sp; from scipy.sparse.csgraph import maximum_flow; import rt
from colgen import some_types
inf=highspy.kHighsInf; SC=2*10**5; BIG=2*10**8
class CG:
    def __init__(s,S,N,limit=6000,seed=0):
        s.N=N; s.q=(1<<N)-1; s.S,s.Ty,s.complete=some_types(S,N,limit); s.rg=random.Random(seed)
        if s.S is None: return                             # strong subadditivity broken: run() reports 'SSA'
        s.r=np.array(s.S[1:],float); s.V=[]; s.cuts={}   # cuts: (a, frozenset of types on side 1) -> score
        s.tt=[sum(1<<m for m in range(1,s.q+1) if m>>i&1) for i in range(N)]+[0]; s.V=list(dict.fromkeys(s.tt)); s.age={}; s.point=None
    def edges(s):
        T=s.V; n=len(T); B=np.array([[t>>j&1 for j in range(1,s.q+1)] for t in T],bool); d=(B[:,None,:]!=B[None,:,:]).sum(2); E=[]
        for i in range(n):
            for j in range(i+1,n):
                if not np.any((d[i]+d[j]==d[i,j])&(d[i]>0)&(d[j]>0)): E.append((i,j))
        s.B=B; s.d=d; s.E=E; s.Ei=np.array([e[0] for e in E]); s.Ej=np.array([e[1] for e in E]); s.ix={e:i for i,e in enumerate(E)}
        s.D=(B[s.Ei]!=B[s.Ej]).T.astype(float); s.tid=[T.index(t) for t in s.tt]
    def route(s,pt):                                      # old point {(typeA,typeB):w} -> weights on the current reduced edges
        w=np.zeros(len(s.E)); pos={t:i for i,t in enumerate(s.V)}; assert all(x<1e-6 for (a,b),x in pt.items() if a not in pos or b not in pos); st=[(pos[a],pos[b],x) for (a,b),x in pt.items() if x>1e-9 and a in pos and b in pos]
        while st:
            i,j,x=st.pop(); k=s.ix.get((min(i,j),max(i,j)))
            if k is not None: w[k]+=x; continue
            z=np.nonzero((s.d[i]+s.d[j]==s.d[i,j])&(s.d[i]>0)&(s.d[j]>0))[0][0]; st+=[(i,z,x),(z,j,x)]
        return w
    def separate(s,w):
        n=len(s.V); W=np.zeros((n+2,n+2),np.int64); wi=np.rint(w*SC).astype(np.int64); W[s.Ei,s.Ej]=wi; W[s.Ej,s.Ei]=wi; viol=[]; ratio=1.0
        for a in range(s.q):
            C=W.copy(); src=[s.tid[i] for i in range(s.N) if (a+1)>>i&1]; snk=[s.tid[i] for i in range(s.N+1) if not(i<s.N and (a+1)>>i&1)]; C[n,src]=BIG; C[snk,n+1]=BIG
            f=maximum_flow(sp.csr_matrix(C.astype(np.int32)),n,n+1); v=f.flow_value/SC
            if s.r[a]>0: ratio=min(ratio,v/s.r[a])
            if v<s.r[a]-2e-5:
                rs=(C-f.flow.toarray())>0
                for s0,mat in((n,rs),(n+1,rs.T)):
                    re=np.zeros(n+2,bool); re[s0]=True; fr=re.copy()
                    while fr.any(): fr=mat[fr].any(0)&~re; re|=fr
                    viol.append((a,re[:n] if s0==n else ~re[:n]))
        return viol,ratio
    def solve(s,tlimit,extra=14,tol=1e-3):
        s.edges(); m=len(s.E); q=s.q; h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        for _ in range(m): h.addVar(0,inf)
        for a in range(q): h.addVar(0,inf); h.changeColCost(m+a,1.0)
        for a in range(q): c=np.nonzero(s.D[a])[0]; h.addRow(-inf,s.r[a],len(c)+1,np.append(c,m+a).astype(np.int32),np.append(np.ones(len(c)),-1.0))
        live=[]; seen=set(); n=len(s.V); lo=0.0; du=np.zeros(0)
        def add(a,z):
            k=(a,z.tobytes())
            if k in seen: return 0
            seen.add(k); c=np.nonzero(z[s.Ei]!=z[s.Ej])[0].astype(np.int32); h.addRow(s.r[a],inf,len(c),c,np.ones(len(c))); live.append((a,z.copy())); return 1
        for a in range(q):
            add(a,s.B[:,a]); z=np.zeros(n,bool); z[[s.tid[i] for i in range(s.N) if (a+1)>>i&1]]=True; add(a,z); z=np.ones(n,bool); z[[s.tid[i] for i in range(s.N+1) if not(i<s.N and (a+1)>>i&1)]]=False; add(a,z)
        for (a,on) in s.cuts: add(a,np.array([t in on for t in s.V]))
        win=s.route(s.point) if s.point else np.full(m,float(s.r.max())); val=lambda w: float(np.maximum(s.D@w-s.r,0).sum()); up=val(win); t0=time.time(); st='timeout'; since=0
        while time.time()-t0<tlimit:
            h.run()
            if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: st='timeout'; break   # audit: never read a failed solve
            lo=h.getInfo().objective_function_value; x=np.array(h.getSolution().col_value); wo=np.maximum(x[:m],0); du=np.array(h.getSolution().row_dual); al=.35; viol=[]
            for _ in range(10):
                w=al*win+(1-al)*wo; viol,ratio=s.separate(w)
                if ratio>.5:
                    wf=w/min(ratio,1.0); u=val(wf)
                    if u<up: up,win=u,wf
                if viol: break
                al/=2.5
            if up<tol: st='realisable'; break
            if not viol: st='realisable' if lo<tol else 'infeasible'; win=wo if lo<tol else win; break
            if lo>tol:
                since+=1
                if since>extra or lo>.8*up: st='infeasible'; break
            new=sum(add(a,z) for a,z in viol)
            if not new: st='infeasible' if lo>tol else 'realisable'; break
        nd=min(len(du),q+len(live)); act=[(live[i-q],abs(du[i])) for i in range(q,nd) if abs(du[i])>1e-9]; s.al=np.maximum(-du[:q],0); s.act=act; s.lo=lo; s.up=up; s.w=win
        s.cuts={(a,frozenset(t for t,b in zip(s.V,z) if b)):y for (a,z),y in act}; s.point={(s.V[i],s.V[j]):x for (i,j),x in zip(s.E,win) if x>1e-9}; return st
    def price(s,Z,deadline):
        if not s.act: return []
        b=np.array([y for _,y in s.act]); side=np.array([z for (_,z),_ in s.act]).T.astype(float); k=len(b); h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        for _ in range(k): h.addVar(0,1)
        h.addVar(-inf,inf); h.changeColCost(k,1.0); base=side@b; out=[]
        for v in range(len(s.V)): h.addRow(-inf,0,k+1,np.arange(k+1,dtype=np.int32),np.append(b*(1-2*side[v]),-1.0))
        for z in Z:
            if time.time()>deadline: break
            D=np.abs(s.B-np.array([z>>j&1 for j in range(1,s.q+1)],bool)).astype(float)@s.al if False else (s.B!=np.array([z>>j&1 for j in range(1,s.q+1)],bool)).astype(float)@s.al
            for v in range(len(s.V)): h.changeRowBounds(v,-inf,float(D[v]-base[v]))
            h.run(); t=h.getInfo().objective_function_value
            if t>1e-7: out.append((t,z,np.array(h.getSolution().col_value)[:k]>.5))
        return sorted(out,key=lambda o:-o[0])
    def run(s,tlimit=300,add=14,zmax=300,verbose=False):
        if s.S is None: return dict(status='SSA')
        t0=time.time(); r=0
        while time.time()-t0<tlimit:
            r+=1; st=s.solve(max(5,tlimit-(time.time()-t0)))
            if verbose: print(f'   round {r} V {len(s.V)} edges {len(s.E)} lo {s.lo:.4f} up {s.up:.3f} cuts kept {len(s.cuts)} t {time.time()-t0:.1f} {st}',flush=True)
            if st!='infeasible': return dict(status=st,used=len(s.V),types=len(s.Ty),rounds=r,sec=time.time()-t0,sol=dict(E=s.E,T=s.V,S=s.S,tid=s.tid,w=s.w))
            Vs=set(s.V); Z=[z for z in s.Ty if z not in Vs]
            if not Z: return dict(status='not' if s.complete else 'partial',lo=s.lo,used=len(s.V),types=len(s.Ty),rounds=r,sec=time.time()-t0)
            if len(Z)>zmax: Z=s.rg.sample(Z,zmax)
            P=s.price(Z,t0+tlimit)
            deg=np.zeros(len(s.V)); np.add.at(deg,s.Ei,s.w); np.add.at(deg,s.Ej,s.w)
            if len(s.V)>45:                                # drop vertices the feasible point does not use and that are not new
                gone={t for t,x in zip(s.V,deg) if x<1e-7 and t not in s.tt and r-s.age.get(t,0)>2} if len(s.Ty)>400 else set()   # pruning kept short lists from ever reaching a no
                s.V=[t for t in s.V if t not in gone]
            new=P[:add] or [(0,z,None) for z in s.rg.sample(Z,min(len(Z),2*add))]; keys=[(a,frozenset(t for t,b in zip(s_V,z) if b)) for s_V in [s._Vsnap()] for (a,z),_ in s.act]
            cuts={k:set(k[1]) for k in keys}
            for _,z,p in new:
                s.V.append(z); s.age[z]=r
                if p is not None:
                    for k,b in zip(keys,p):
                        if b: cuts[k].add(z)
            s.cuts={(k[0],frozenset(v)):1 for k,v in cuts.items()}
        return dict(status='timeout',used=len(s.V),types=len(s.Ty),rounds=r,sec=time.time()-t0)
    def _Vsnap(s): return s.Vold
_solve=CG.solve
def solve(s,*a,**k): r=_solve(s,*a,**k); s.Vold=list(s.V); return r
CG.solve=solve
def colgen2(S,N,tlimit=300,limit=6000,seed=0,**k): return CG(S,N,limit,seed).run(tlimit,**k)
if __name__=='__main__':
    import pickle; from exact39 import check
    show=lambda n,d,U=None: print(n,{k:(round(v,3) if isinstance(v,float) else v) for k,v in d.items() if k!='sol'},'exact',U and d['status']=='realisable' and check(U,d['sol']),flush=True)
    for k in ('DF','EF'): U=pickle.load(open(f'data/cand_{k}.pkl','rb'))[3]; show(k,colgen2(U,6),U)
    show('GHZ4 (expect not)',colgen2([0]+[int((m&7)!=0) for m in range(1,64)],6))
    B=sorted(json.load(open('data/merge_unsettled_2000.json')),key=lambda b:b[1]); U=B[int(sys.argv[1])][3]; show('unsettled',colgen2(U,6,tlimit=float(sys.argv[2]),verbose=True),U)
