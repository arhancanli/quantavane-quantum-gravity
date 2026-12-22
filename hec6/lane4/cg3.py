"""cg2 with greedy reduction of the number of coordinates, then the full cube LP. usage cg3.py N cpu seed mtarget shapes"""
from cg2 import *
def reduce_(r,rng,t1,tmax):
    h=r.h; z=r.x[:r.nz]; sup=set(np.nonzero(z>1e-9)[0].tolist()); val=r.solve(t1)
    off=[i for i in range(r.nz) if i not in sup]
    if off: h.changeColsBounds(len(off),np.array(off,np.int32),np.zeros(len(off)),np.zeros(len(off)))
    keep=set(sup)
    for i in rng.permutation(sorted(sup)):
        if time.process_time()>t1: break
        i=int(i); h.changeColBounds(i,0.,0.); v=r.solve(t1)
        if v<1e-6: h.changeColBounds(i,0.,np.inf)
        else: keep.discard(i)
    r.solve(t1); return keep
def free(r): h=r.h; h.changeColsBounds(r.nz,np.arange(r.nz,dtype=np.int32),np.zeros(r.nz),np.full(r.nz,np.inf))
if __name__=='__main__':
    N=int(sys.argv[1]);cap=float(sys.argv[2]);rng=np.random.default_rng(int(sys.argv[3])); mt=int(sys.argv[4]); best=[]
    for sh in sys.argv[5:]:
        side,E=theta(tuple(map(int,sh.split(',')))) if sh[0] in '123456789' else graph(eval(sh)); C=colourings(E,N); nC=len(C); C=[C[i] for i in rng.permutation(nC)]; st={}; t0=time.process_time(); ex=[];done=0
        for c in C:
            if time.process_time()-t0>cap: break
            r=RG(side,E,N,c); lim=min(t0+cap,time.process_time()+cap/3); fin=None
            for rep in range(6):
                s,v=run2(r,rng,lim,maxm=mt,maxex=150)
                if s=='ZERO': fin='ZERO'; break
                if s=='EXT1':
                    m=int((r.x[:r.nz]>1e-9).sum()); m,w,q,lab,T=cubeval(r); ex.append((c,m,round(v,4),round(float(w),4))); fin='EXT1'
                    if w>1e-7: best.append((m,float(w),sh,side,E,c,T,q,lab)); fin='FAIL'; break
                    break
                if s.startswith('BIG'):
                    k=reduce_(r,rng,lim,mt); s2,v2=run2(r,rng,lim,maxm=mt,maxex=150); fin='R'+s2
                    if s2=='EXT1':
                        m,w,q,lab,T=cubeval(r); ex.append((c,m,round(v2,4),round(float(w),4)))
                        if w>1e-7: best.append((m,float(w),sh,side,E,c,T,q,lab)); fin='FAIL'; break
                    free(r)
                else: fin=s; break
            done+=1; st[fin]=st.get(fin,0)+1
        ex.sort(key=lambda e:-e[3]); print('RESULT cg3 N',N,sh,'colourings',nC,'done',done,st,ex[:5],round(time.process_time()-t0,1),flush=True)
        if best: pickle.dump(best,open(f'cg3_{N}_{sys.argv[5].replace(",","")}.pkl','wb'))
