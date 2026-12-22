"""Column generation over vertex types. Solve on a small set V; if the LP is infeasible there, price every other type z by the l1
extension test: z helps iff no p in [0,1]^cuts has sum_c beta_c|p_c - side_c(v)| <= sum_J alpha_J [z_J != v_J] for every v in V."""
import sys,time,json,random,pickle; import numpy as np, highspy; import rt; from inout import inout
def price(d,V,Z,q):
    dual=d['dual']; al=np.maximum(-dual[:q],0); be=np.maximum(dual[q:q+len(d['cuts'])],0); act=[i for i in range(len(d['cuts'])) if be[i]>1e-9]
    if not act: return []
    b=be[act]; side=np.array([d['cuts'][i][1] for i in act]).T.astype(float)            # |V| x cuts
    bv=np.array([[t>>j&1 for j in range(1,q+1)] for t in V],float); inf=highspy.kHighsInf; k=len(act); out=[]
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
    for _ in range(k): h.addVar(0,1)
    h.addVar(-inf,inf); h.changeColCost(k,1.0)
    base=side@b                                                                            # sum over sides equal to 1
    for v in range(len(V)): h.addRow(-inf,0,k+1,np.arange(k+1,dtype=np.int32),np.append(b*(1-2*side[v]),-1.0))
    for z in Z:
        bz=np.array([z>>j&1 for j in range(1,q+1)],float); D=np.abs(bv-bz)@al
        for v in range(len(V)): h.changeRowBounds(v,-inf,float(D[v]-base[v]))
        h.run(); t=h.getInfo().objective_function_value
        if t>1e-7: out.append((t,z))
    return sorted(out,reverse=True)
def some_types(S,N,limit):
    """as rt.best_types, but keeps a partial list (complete=False) when every purifier choice has more than limit types"""
    import subprocess
    best=None
    for o in range(N+1):
        W=S if o==N else rt.swap_purifier(S,N,o); r=subprocess.run([rt.HERE+'ntypes_partial',str(N),str(limit)],input=' '.join(str(rt.ival(x)) for x in W[1:]),capture_output=True,text=True)
        if r.returncode==2: return None,None,False
        if r.returncode not in(0,3): raise RuntimeError(f'ntypes_partial failed (code {r.returncode}): no verdict')
        T=[int(x,16) for x in r.stdout.split()]; tt=[sum(1<<m for m in range(1,1<<N) if m>>i&1) for i in range(N)]+[0]
        if r.returncode==0 and not set(tt)<=set(T): raise RuntimeError('label list lacks a party: no verdict')
        c=(r.returncode!=3,-len(T))
        if best is None or c>best[0]: best=(c,W,T)
    return best[1],best[2],best[0][0]
def colgen(S,N,add=12,tlimit=600,limit=20000,verbose=False,seed=0,zmax=None):
    W,Ty,complete=some_types(S,N,limit)
    if W is None: return dict(status='SSA')
    q=(1<<N)-1; tt=[sum(1<<m for m in range(1,q+1) if m>>i&1) for i in range(N)]+[0]; V=list(dict.fromkeys(tt)); t0=time.time(); r=0; rg=random.Random(seed)
    while time.time()-t0<tlimit:
        r+=1; d=inout(W,N,V,tlimit=120)
        if d['status']=='realisable': return dict(status='realisable',used=len(V),types=len(Ty),rounds=r,sec=time.time()-t0,sol=d)
        if d['status']=='timeout': return dict(status='timeout',used=len(V),types=len(Ty),rounds=r,sec=time.time()-t0)
        Z=[z for z in Ty if z not in set(V)]
        if zmax and len(Z)>zmax: Z=rg.sample(Z,zmax)
        if not Z: return dict(status='not' if complete else 'partial',lo=d['lo'],used=len(V),types=len(Ty),rounds=r,sec=time.time()-t0,sol=d)
        c=price(d,V,Z,q)
        if verbose: print(f'   round {r} V {len(V)} lo {d["lo"]:.4f} helpful {len(c)} t {time.time()-t0:.1f}',flush=True)
        new=[z for _,z in c[:add]] or rg.sample(Z,min(len(Z),2*add)); V+=new
    if len(V)==len(Ty) and complete:                       # whole type set in use: one last solve gives a verdict either way
        d=inout(W,N,V,tlimit=300); return dict(status=d['status'],lo=d['lo'],used=len(V),types=len(Ty),rounds=r+1,sec=time.time()-t0,sol=d)
    return dict(status='timeout',used=len(V),types=len(Ty),rounds=r,sec=time.time()-t0)
if __name__=='__main__':
    show=lambda n,d: print(n,{k:(round(v,3) if isinstance(v,float) else v) for k,v in d.items() if k!='sol'},flush=True)
    for k in ('DF','EF'): show(k,colgen(pickle.load(open(f'data/cand_{k}.pkl','rb'))[3],6))
    show('GHZ4 (expect not)',colgen([0]+[int((m&7)!=0) for m in range(1,64)],6))
