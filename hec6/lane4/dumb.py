import sys,time; from types_ import *
t0=time.process_time()
for sh in [(1,5,5),(3,3,5),(2,4,6),(4,4,4),(3,5,5)]:
    for N in (3,4):
        side,E=theta(sh); C=colourings(E,N); rng=np.random.default_rng(0); C=[C[i] for i in rng.permutation(len(C))][:40]; B=build(side,E,N); r=[solve(B,side,E,c,N)[0] for c in C]
        print('RESULT',sh,'N',N,'types',B[5],'colourings tried',len(C),'positive',sum(v>1e-7 for v in r),'max',round(max(r,default=0),4),round(time.process_time()-t0,1),flush=True)
        if time.process_time()-t0>12: sys.exit()
