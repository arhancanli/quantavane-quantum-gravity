"""Alternating search, second version. rho(c) = (largest lam such that S_c - lam*Bell keeps a graph with only AX_i, AB bounded above) / g(c).
rho < 1 is a counterexample for these positive regions. Step 1 (c fixed) gives lam and a valid inequality e' with Bell value 1;
step 2 (e' fixed) finds the graph with g>=1 minimising e'(S_c). Both are LPs, so rho never increases."""
import sys,time; import numpy as np, highspy; from seesaw import Prob,inf
def lp(): h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); return h
def crossing(p,z): return np.nonzero(z[p.Ei]!=z[p.Ej])[0]
def extract(p,c,maxit=200):
    regs=[r for r in range(1,p.q+1) if p.ok[r]]; S,_=p.mincuts(c,regs); D=np.array([c[p.dir==i].sum() for i in range(p.m+1)]); g=(S[1]+S[2]-D[p.m])/2
    if g<=1e-5: return None
    h=lp()
    for _ in range(p.M): h.addVar(0,inf)
    h.addVar(0,1e3); h.changeColCost(p.M,-1.0)
    for i in range(p.m+1): k=np.nonzero(p.dir==i)[0]; b=1.0 if i<p.m else 0.0; k=np.append(k,p.M).astype(np.int32); h.addRow(-inf,float(D[i]),len(k),k,np.append(np.ones(len(k)-1),b))
    rows=[]; seen=set()
    def add(r,z):
        key=(r,z.tobytes())
        if key in seen: return 0
        seen.add(key); k=np.append(crossing(p,z),p.M).astype(np.int32); h.addRow(float(S[r]),inf,len(k),k,np.append(np.ones(len(k)-1),1.0 if p.sep[r] else 0.0)); rows.append(r); return 1
    for r in regs: z=np.zeros(p.n,bool); z[[p.term[i] for i in range(p.N) if r>>i&1]]=True; add(r,z)
    for it in range(maxit):
        h.run(); x=np.array(h.getSolution().col_value); lam=x[p.M]; V,C=p.mincuts(x[:p.M],regs); new=sum(add(r,z) for r in regs if V[r]+lam*p.sep[r]<S[r]-2e-4 for z in C[r])
        if not new: break
    du=np.array(h.getSolution().row_dual); z=np.abs(du[:p.m+1]); b={}
    for r,y in zip(rows,du[p.m+1:]):
        if abs(y)>1e-9: b[r]=b.get(r,0)+abs(y)
    return lam/g,z,b,g
def worst(p,z,b,maxit=200):
    b=dict(b); R=sorted(set(b)|{1,2}); pos={r:p.M+i for i,r in enumerate(R)}; h=lp()
    for e in range(p.M): h.addVar(0,20.0); h.changeColCost(e,float(z[p.dir[e]]))
    for r in R: h.addVar(0,inf); h.changeColCost(pos[r],-float(b.get(r,0)))
    k=np.append(np.nonzero(p.dir==p.m)[0],[pos[1],pos[2]]).astype(np.int32); h.addRow(2.0,inf,len(k),k,np.append(-np.ones(len(k)-2),[1.0,1.0])); seen=set()
    def add(r,zc):
        key=(r,zc.tobytes())
        if key in seen: return 0
        seen.add(key); k=np.append(crossing(p,zc),pos[r]).astype(np.int32); h.addRow(-inf,0.0,len(k),k,np.append(-np.ones(len(k)-1),1.0)); return 1
    for r in R: v=np.zeros(p.n,bool); v[[p.term[i] for i in range(p.N) if r>>i&1]]=True; add(r,v)
    for it in range(maxit):
        h.run(); x=np.array(h.getSolution().col_value); V,C=p.mincuts(x[:p.M],R); new=sum(add(r,zc) for r in R if V[r]<x[pos[r]]-2e-4 for zc in C[r])
        if not new: break
    return h.getInfo().objective_function_value,x[:p.M]
def start(p,rng):
    for _ in range(400):
        d=rng.choice([.2,.35,.5,.8]); c=rng.integers(1,4,p.M)*(rng.random(p.M)<d)*1.0; c[p.dir==p.m]*=rng.choice([0,.5,1]); V,_=p.mincuts(c,[1,2]); g=(V[1]+V[2]-c[p.dir==p.m].sum())/2
        if g>.05: return c/g
def descend(p,rng,rounds=15):
    c=start(p,rng); hist=[]; best=None
    if c is None: return 9,hist,None
    for _ in range(rounds):
        r=extract(p,c)
        if r is None: break
        rho,z,b,g=r; hist.append(round(float(rho),4))
        if best is None or rho<best[0]-1e-3: best=(rho,c.copy(),z,b)
        else: break
        v,c=worst(p,z,b)
    return (best[0] if best else 9),hist,best
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); lab=lambda P,*X:[sum(1<<i for i,x in enumerate(X) if q in x) for q in P]
    p=Prob(lab('CDEFGO','CDE','EGO','DFO','CFG')); print('t=6 K4 pattern (known to fail: some rho must be < 1)',flush=True); k=0
    while time.time()-t0<float(sys.argv[2]): b,hist,_=descend(p,rng); k+=1; print('  start',k,'rho',round(float(b),4),hist,f'{time.time()-t0:.0f}s',flush=True)
