import resource; from hunt import *; import pc
r=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20
rng=np.random.default_rng(1); lib=[x for x in LIB if len(x[1])<=8]; c,W=lib[rng.integers(len(lib))]; G=libgraph(c,W); n=8; P=[sum(1<<k for k,x in enumerate(W) if x>>i&1) for i in range(4)]; v=int(rng.integers(n)); tm=time.process_time
t=tm(); R=decide(G,n,v,0.0,P,rng,grow=0); h,cb,c,zz,bb,ac,_=R; print('extract0',cb.its,f'{tm()-t:.2f}',r(),'ac',len(ac),'supp',int((bb>1e-9).sum()))
t=tm(); d=cb.worst(zz,bb,v,.167,ac); print('worst',cb.its,f'{tm()-t:.2f}',r(),flush=True)
S=cb.S(d)[0]; dd=zz@cb.D(d); h0=dd-bb@S; h1=dd-bb@Sth(S,n,v,1.0); t2=h0/(h0-h1); print('h0,h1,t2',h0,h1,t2,'edges used',int((d>1e-9).sum()))
G2=cb.graph(d); i=[]
c2=cb.embed(G2,rng); S,T,D,g=problem(cb,c2,v,t2); M=cb.M; t=tm(); h=cb.extract(c2,T,D,g); print('extract at t2',cb.its,f'{tm()-t:.2f}',r(),'rows',len(cb.rr),'h',h[0],flush=True)
S2=cb.S(h[3])[0]; vi=T-S2-(h[0]+g)*cb.sep; vi[256]=0; print('max viol after',vi.max())

for bad in (25,60):
    pc.BAD=bad; pc.CACHE.clear(); rng=np.random.default_rng(1); i=[]; t=tm(); R=decide(G2,n,v,t2,P,rng,grow=2,info=i); print('BAD',bad,[(a,b,c_,float(d)) for a,b,c_,d in i],f'{tm()-t:.2f}',r(),R[6],'rows',len(R[1].rr),flush=True)
