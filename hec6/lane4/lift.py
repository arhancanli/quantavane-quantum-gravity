"""take N=3 colourings positive in the pairwise type LP and solve the full cube LP on the support types. usage lift.py N cpu shapes..."""
import sys,time,pickle; from types_ import *
N=int(sys.argv[1]);cap=float(sys.argv[2]);t0=time.process_time(); best=[]
for s in sys.argv[3:]:
    sh=tuple(map(int,s.split(','))); side,E=theta(sh); C=colourings(E,N); rng=np.random.default_rng(1); C=[C[i] for i in rng.permutation(len(C))]; B=build(side,E,N); out=[];npos=0;t1=time.process_time()
    for c in C:
        if time.process_time()-t1>cap: break
        v,x=solve(B,side,E,c,N)
        if v<1e-7: continue
        npos+=1; T=[B[1][i] for i in range(B[5]) if x[i]>1e-7]
        if len(T)>7: out.append((len(T),round(v,4),'skip')); continue
        w,q,lab=cube(side,E,c,N,T); out.append((len(T),round(v,4),round(w,4)))
        if w>1e-7: best.append((w,len(T),sh,side,E,c,T,q,lab))
    print('RESULT lift N',N,sh,'colourings',len(C),'pairwise positive',npos,'(m, pairwise, cube):',sorted(set(out),key=lambda t:-(t[2] if t[2]!='skip' else 0))[:8],round(time.process_time()-t0,1),flush=True)
if best:
    best.sort(key=lambda r:(r[1],-r[0])); pickle.dump(best,open(f'lift_{N}.pkl','wb')); w,m,sh,side,E,c,T,q,lab=best[0]; print('smallest m',m,'value',w,sh,'labels',[format(l,f'0{m}b') for l in lab],'side',side); print('E',E,c)
    n=1<<m; print('z',np.round(q[N*n:]/q[N*n:].min(),3)); print(np.round(q[:N*n].reshape(N,n)/q[N*n:].min(),2))
