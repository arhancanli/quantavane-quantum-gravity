"""Row and label generation for a coloured reverse-pair graph: all Lipschitz rows (sign vectors) lazy, extra cube vertices as full labels.
obj 'fail': demand - budgets (positive = violation of (G')).  usage cg2.py N cpu seed shape(s) as python lists via graph()/theta()"""
import sys,time,pickle,itertools; from feas import *
class RG:
    def __init__(s,side,E,N,c,types=None):
        s.side,s.E,s.N,s.c=side,E,N,c; n=len(side); s.n=n
        T=types if types is not None else [0]+[S for S in range(1,1<<n) if all(not(S>>x&1) or S>>y&1 for x,y in E)]; s.T=T; s.nz=nz=len(T)
        s.mem=[np.array([S>>i&1 for S in T],float) for i in range(n)]+[np.zeros(nz),np.ones(nz)]; s.off=[nz+l*N for l in range(n+2)]
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); s.h=h; s.nv=nz+N*(n+2); ub=np.full(s.nv,np.inf); ub[nz+N*n:nz+N*n+N]=0
        h.addVars(s.nv,np.zeros(s.nv),ub); h.addRow(1.,1.,nz,np.arange(nz,dtype=np.int32),np.ones(nz)); g=np.zeros(s.nv); P=lambda l,k:s.off[l]+k
        for (x,y),k in zip(E,c): g[P(x,k)]+=1; g[P(y,k)]-=1
        for v,sd in enumerate(side):
            cs=[k for (e,k) in zip(E,c) if v in e]; w=.5*max(cs.count(k) for k in set(cs))
            if sd==1: g[:nz]-=w*s.mem[v]; g[[P(v,k) for k in range(N)]]+=w
            else: g[:nz]-=w*(1-s.mem[v]); g[[P(n+1,k) for k in range(N)]]+=w; g[[P(v,k) for k in range(N)]]-=w
        s.g=g; h.changeColsCost(s.nv,np.arange(s.nv,dtype=np.int32),-g); s.sg=np.array(list(itertools.product((1,-1),repeat=N)),float); s.nr=0
        for l in range(n): s.ble(l)
    def ble(s,l):
        for k in range(s.N): s.h.addRow(-np.inf,0.,2,np.array([s.off[l]+k,s.off[s.n+1]+k],np.int32),np.array([1.,-1.]))
        M=s.mem[l]; w=np.nonzero(M)[0]; p=[s.off[l]+k for k in range(s.N)]; b=[s.off[s.n+1]+k for k in range(s.N)]
        s.h.addRow(-np.inf,0.,len(w)+s.N,np.array(list(w)+p,np.int32),np.array([-1.]*len(w)+[1.]*s.N)); w=np.nonzero(M==0)[0]
        s.h.addRow(-np.inf,0.,len(w)+2*s.N,np.array(list(w)+p+b,np.int32),np.array([-1.]*len(w)+[-1.]*s.N+[1.]*s.N))
    def add(s,v): s.off.append(s.h.getNumCol()); s.mem.append(np.asarray(v,float)); s.h.addVars(s.N,np.zeros(s.N),np.full(s.N,np.inf)); s.ble(len(s.off)-1)
    def solve(s,t1):
        while 1:
            s.h.run(); x=np.array(s.h.getSolution().col_value); s.x=x; val=float(s.g@x[:s.nv])
            if val<1e-7 or time.process_time()>t1: return val
            M=np.array(s.mem); p=np.array([x[o:o+s.N] for o in s.off]); z=x[:s.nz]; sup=np.nonzero(z>1e-10)[0]; Ms=M[:,sup]
            d=(np.abs(Ms[:,None]-Ms[None])@z[sup]); v=np.abs(p[:,None]-p[None]).sum(2)-d; iu=np.triu_indices(len(M),1); vv=v[iu]; o=np.argsort(-vv)[:60]; ad=0
            for j in o:
                if vv[j]<1e-8: break
                a,b=iu[0][j],iu[1][j]; sg=np.sign(p[a]-p[b]); sg[sg==0]=1; w=np.nonzero(M[a]!=M[b])[0]
                s.h.addRow(-np.inf,0.,len(w)+2*s.N,np.array(list(w)+[s.off[a]+k for k in range(s.N)]+[s.off[b]+k for k in range(s.N)],np.int32),np.concatenate([-np.ones(len(w)),sg,-sg])); ad+=1; s.nr+=1
            if not ad: return val
def onept(p,d,N,rng):
    vals=[sorted(set(np.round(p[:,k],8))) for k in range(N)]; tot=np.prod([len(v) for v in vals])
    Q=np.array(list(itertools.product(*vals))) if tot<=3000 else np.stack([rng.choice(v,3000) for v in vals],1)
    dist=np.abs(Q[:,None,:]-p[None]).sum(2); viol=np.full(d.shape[1],9.)
    for i in range(0,len(Q),300): viol=np.minimum(viol,(dist[i:i+300][:,:,None]-d[None]).max(1).min(0))
    return viol
def run2(r,rng,t1,maxm=10,maxex=80):
    N=r.N; hd=None
    while 1:
        val=r.solve(t1)
        if val<1e-7: return 'ZERO',val
        if time.process_time()>t1: return 'TIME',val
        z=r.x[:r.nz]; sup=np.nonzero(z>1e-9)[0]; m=len(sup)
        if m>maxm: return 'BIGm%d'%m,val
        if len(r.off)>maxex: return 'MAXEX',val
        M=np.array(r.mem); p=np.array([r.x[o:o+N] for o in r.off]); W=np.array(list(itertools.product((0,1),repeat=m)),float); have={tuple(a) for a in M[:,sup]}
        d=np.array([np.abs(W-M[l][sup])@z[sup] for l in range(len(M))]); viol=onept(p,d,N,rng); o=np.argsort(-viol); ad=0
        for i in o[:15]:
            if viol[i]<1e-7: break
            if ext_lp(p,d[:,i],N,p[r.n+1])>1e-7:
                hdm=np.array([[bin(a^r.T[j]).count('1') for j in sup] for a in r.T]); r.add(W[i][(hdm+rng.random(hdm.shape)*.5).argmin(1)]); ad+=1
                if ad>=4: break
        if not ad: return 'EXT1',val
def cubeval(r):
    T=[r.T[i] for i in np.nonzero(r.x[:r.nz]>1e-9)[0]]; return (len(T),)+cube(r.side,r.E,r.c,r.N,T)+(T,)
if __name__=='__main__':
    N=int(sys.argv[1]);cap=float(sys.argv[2]);rng=np.random.default_rng(int(sys.argv[3])); best=[]
    for sh in sys.argv[4:]:
        side,E=theta(tuple(map(int,sh.split(',')))) if sh[0] in '123456789' else graph(eval(sh)); C=colourings(E,N); nC=len(C); C=[C[i] for i in rng.permutation(nC)]; st={}; t0=time.process_time(); ex=[];done=0
        for c in C:
            if time.process_time()-t0>cap: break
            r=RG(side,E,N,c); s,v=run2(r,rng,min(t0+cap,time.process_time()+cap/3)); done+=1; st[s]=st.get(s,0)+1
            if s=='EXT1':
                m=int((r.x[:r.nz]>1e-9).sum())
                if m<=8: m,w,q,lab,T=cubeval(r); ex.append((c,m,round(v,4),round(float(w),4))); w>1e-7 and best.append((m,float(w),sh,side,E,c,T,q,lab))
                else: ex.append((c,m,round(v,4),'big')); pickle.dump((sh,side,E,N,c,r.T,r.x,r.off,[a for a in r.mem]),open(f'big_{N}.pkl','wb'))
        print('RESULT cg2 N',N,sh,'colourings',nC,'done',done,st,ex[:6],round(time.process_time()-t0,1),flush=True)
        if best: pickle.dump(best,open(f'cg2_{N}.pkl','wb'))
