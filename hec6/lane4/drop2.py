"""homotopy version of drop.py: violation fixed to 1, minimise the weight of one terminal, alternate with the data LP; drop it when the weight reaches 0. usage drop2.py cpu seed certs"""
import sys,json,time; from drop import *
import inspect
src=inspect.getsource(graphlp).replace('def graphlp(m,N,z,p,b,lab,sig)','def glm(m,N,z,p,b,lab,sig,alive,pen)').replace("h.addRow(0.,1.,t,np.arange(nE,ne,dtype=np.int32),np.ones(t))","pass")
src=src[:src.index("    h.changeColsCost")]+"""    nzv=np.nonzero(g)[0]; h.addRow(1.,1.,len(nzv),nzv.astype(np.int32),g[nzv]); co=np.zeros(nv); co[:ne]=1e-4; co[nE:ne]+=np.array(pen); h.changeColsCost(nv,np.arange(nv,dtype=np.int32),co)
    h.changeColsBounds(t,np.arange(nE,ne,dtype=np.int32),np.zeros(t),np.array([inf if a else 0. for a in alive])); h.run()
    if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None
    x=np.array(h.getSolution().col_value); return E,x[:nE],x[nE:ne],[x[val(j)] for j in range(nc)]
"""
exec(src)
def step(P,lab,sig,q,alive,pen):
    N,n=P.N,P.n; p=q[:N*n].reshape(N,n); z=q[N*n:]; r=glm(P.m,N,z,p,p[:,-1],lab,sig,alive,pen)
    if r is None: return None
    E,cc,ww,S=r; g0=(S[N]+S[N+1]-ww.sum())/2; return datalp(P,lab,sig,E,cc,ww,S,g0),ww
if __name__=='__main__':
    cpu=float(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); t0=time.process_time(); nf=len(sys.argv)-3
    for a,fn in enumerate(sys.argv[3:]):
        d=json.load(open(fn)); m,N=d['m'],d['N']; z=np.array(d['z'],float); q0=np.r_[np.array(d['p'],float).ravel(),z]/z.sum(); lab,sig=d['labels'],d['sigma']; t=len(lab); P=Prob(m,N); P.best(np.zeros(P.nq)); tl=t0+cpu*(a+1)/nf; hist=[]; best=(99,)
        for k in range(N):
            for x in range(1,P.n-1): P.h2.addRow(-np.inf,0.,2,np.array([k*P.n+x,k*P.n+P.n-1],np.int32),np.array([1.,-1.]))
        while time.process_time()<tl:
            alive=[w>0 for w in d['w']]; q=q0.copy()
            for j in rng.permutation(t):
                if not alive[j]: continue
                qq=q; pen=[0.]*t; pen[j]=1.; last=9e9; stall=0
                for _ in range(15):
                    r=step(P,lab,sig,qq,alive,pen)
                    if r is None or time.process_time()>tl: break
                    qq,ww=r
                    if ww[j]<1e-9: alive=[al and w>1e-9 for al,w in zip(alive,ww)]; q=qq; break
                    stall=stall+1 if ww[j]>last-1e-7 else 0; last=min(last,ww[j])
                    if stall>1: break
            k=sum(alive); hist.append(k)
            if k<best[0]: best=(k,[(format(l,f'0{m}b'),''.join(map(str,s))) for l,s,x in zip(lab,sig,alive) if x]); json.dump(dict(m=m,N=N,q=q.tolist(),lab=lab,sig=sig,alive=[bool(x) for x in alive]),open(f'd2_{N}_{k}.json','w'))
        print('RESULT drop2',fn,'m',m,'N',N,'runs',len(hist),'t reached',sorted(set(hist)),best,round(time.process_time()-t0,1),flush=True)
