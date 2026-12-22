import resource,sys,time; from pc import *; import pickle,glob; from hunt import LIB,libgraph
r=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20
rng=np.random.default_rng(0); print('import',r(),flush=True); c,W=[x for x in LIB if len(x[1])==8][0]; G=libgraph(c,W); n=8; P=[sum(1<<k for k,x in enumerate(W) if x>>i&1) for i in range(4)]
for th,v in ((0,None),(0,3),(1.0,3)):
    t=time.process_time(); i=[]; R=decide(G,n,v,th,P,rng,grow=2,info=i); print(th,v,round(R[0],4),R[6],i,f'{time.process_time()-t:.2f}s','rss',r(),'rows',len(R[1].rr),flush=True)
t=time.process_time(); lg=[]; g2,th,P2=remove(G,n,3,P,rng,log=lg,rounds=4); print('remove',th,lg,len(P2),f'{time.process_time()-t:.1f}s','rss',r())
