import sys; sys.path.insert(0,'kaggle'); from run import *; import run,faulthandler; faulthandler.dump_traceback_later(9,exit=True)
run.NW=1; rng=np.random.default_rng(int(sys.argv[1])); t=time.time(); T=lambda:f'{time.time()-t:.2f}'
for j in range(3):
    g=libstart(rng) if j%2 else cubestart(rng); print('drawn',g is not None,T(),flush=True)
    if g is None: continue
    G,n0,P=g; r=decide(G,n0,None,0,P,rng,grow=0); print('n',n0,'h',float(r[0]),r[1].its,T(),flush=True)
    if r[0]<-TOL:
        q0=ineq(r[1],r[3],r[4])
        for to in (6,5):
            q=q0; n=n0
            while n>to: q=empty(q,n,int(rng.integers(n))); q={a:b for a,b in q.items() if abs(b)>1e-9}; n-=1
            v,cb,c=minimum(q,n,3); print('  to',to,'terms',len(q),'nodes',cb.nv,cb.M,'val',v,T(),flush=True)
