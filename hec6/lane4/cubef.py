"""full-cube version of feas.py: max delta with p Lipschitz on the whole cube over the support types (plus nothing else). usage cubef.py N cpu mmax shapes"""
import sys,time,pickle; from feas import *
def cubeF(side,E,c,N,types,rng=None):
    m=len(types); P=Prob(m,N); n=P.n; full=n-1; lab=[sum((S>>i&1)<<j for j,S in enumerate(types)) for i in range(len(side))]; Z=N*n
    P.best(np.zeros(P.nq)); h=P.h2; dl=h.getNumCol(); h.addVar(0.,1.); inf=np.inf
    for k in range(N):
        for x in range(1,n-1): h.addRow(-inf,0.,2,np.array([k*n+x,k*n+full],np.int32),np.array([1.,-1.]))
    for (x,y),k in zip(E,c): h.addRow(0.,inf,3,np.array([k*n+lab[x],k*n+lab[y],dl],np.int32),np.array([1.,-1.,-1.]))
    for v,sd in enumerate(side):
        l=lab[v]
        if sd==1: w=[Z+i for i in range(m) if l>>i&1]; ks=[k*n+l for k in range(N)]; h.addRow(-inf,0.,len(w)+N+1,np.array(w+ks+[dl],np.int32),np.array([1.]*len(w)+[-1.]*N+[-2.]))
        else: w=[Z+i for i in range(m) if not l>>i&1]; ks=[k*n+full for k in range(N)]+[k*n+l for k in range(N)]; h.addRow(-inf,0.,len(w)+2*N+1,np.array(w+ks+[dl],np.int32),np.array([1.]*len(w)+[-1.]*N+[1.]*N+[-2.]))
    h.changeColsCost(P.nq,np.arange(P.nq,dtype=np.int32),np.zeros(P.nq)); h.changeColCost(dl,-1.); h.run(); x=np.array(h.getSolution().col_value); return x[dl],x[:P.nq],lab
if __name__=='__main__':
    N=int(sys.argv[1]); cap=float(sys.argv[2]); mm=int(sys.argv[3]); rng=np.random.default_rng(0); best=[]
    for s in sys.argv[4:]:
        es=eval(s); side,E=graph(es); C=colourings(E,N); C=[C[i] for i in rng.permutation(len(C))]; t1=time.process_time(); out=[]
        for c in C:
            if time.process_time()-t1>cap: break
            f=FG(side,E,N,c); st,it,v,x=run(f,c,40,rng,t1+cap)
            if st!='EXT1': out.append((c,st)); continue
            T=[f.B[1][i] for i in range(f.B[5]) if x[i]>1e-8]
            if len(T)>mm: out.append((c,'m',len(T))); continue
            w,q,lab=cubeF(side,E,c,N,T); out.append((c,len(T),round(v,3),round(w,4)))
            if w>1e-7: best.append((len(T),w,s,side,E,c,T,q,lab))
        print('RESULT cubef N',N,s,'of',len(C),'colourings; full-cube feasible:',[o for o in out if len(o)==4 and o[3]>1e-7][:6],'| not on support:',[o for o in out if len(o)==4 and o[3]<1e-7][:6],'| ZERO',sum(o[1]=='ZERO' for o in out),'big m',[o[2] for o in out if o[1]=='m'],round(time.process_time()-t1,1),flush=True)
    if best: pickle.dump(best,open(f'cubef_{N}.pkl','wb'))
