import resource,sys,time; from pc import *; from hunt import *
r=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20
sd=int(sys.argv[1]); rng=np.random.default_rng(sd); lib=[x for x in LIB if len(x[1])<=8]; c,W=lib[rng.integers(len(lib))]; G=libgraph(c,W); n=8; P=[sum(1<<k for k,x in enumerate(W) if x>>i&1) for i in range(4)]; t0=time.process_time(); T=lambda:f'{time.process_time()-t0:.1f}s rss {r()}'
while n>6:
    v=int(rng.integers(n)); lg=[]; t=time.process_time()
    try: G2,th,P=remove(G,n,v,P,rng,log=lg,tend=time.time()+9)
    except TimeoutError: print('timeout',lg,T(),flush=True); break
    print(n,v,round(float(th),3),lg,len(P),T(),flush=True)
    if G2 is None: break
    G=G2; n-=1
if n==6:
    d=decide(G,6,None,0,P,rng,grow=2); print('six h',d[0],T(),flush=True); t=time.process_time(); hk=[round(float(decide(G,6,None,0,q,rng,grow=0)[0]),4) for q in K4[:10]]; print('K4',hk,T())
