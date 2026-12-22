"""Upper bound over ALL cubes for a coloured theta: type LP plus Lipschitz constraints at extra cube vertices v (any 0/1 function of the types is a cube vertex), added
while the current solution does not extend to v. Ends with bound 0 (no failure of this shape for any m), or with a solution to be tested on its full support cube.
usage: cutgen.py N cpu shape [maxiter]"""
import sys,time,pickle,itertools; from types_ import *
from scipy.optimize import linprog
def ext_lp(P0,d,N,bt):     # min tau: |q-P0_u|_1 <= d_u + tau, 0<=q<=b
    L=len(d); A=[];b=[]; nv=N+N*L+1
    for u in range(L):
        for k in range(N):
            for s in (1,-1):
                r=np.zeros(nv);r[k]=s;r[N+N*u+k]=-1;A.append(r);b.append(s*P0[u,k])
        r=np.zeros(nv);r[N+N*u:N+N*u+N]=1;r[-1]=-1;A.append(r);b.append(d[u])
    c=np.zeros(nv);c[-1]=1; R=linprog(c,A_ub=np.array(A),b_ub=b,bounds=[(0,bt[k]) for k in range(N)]+[(0,None)]*(N*L)+[(None,None)]); return R.fun
class CG:
    def __init__(s,side,E,N): s.side,s.E,s.N=side,E,N; s.B=build(side,E,N); s.ex=[]
    def add(s,v):      # v: 0/1 vector over types
        h,T,mem,pi,nv,nz,n=s.B; N=s.N; L=n+2; c0=h.getNumCol(); ub=np.full(N+N*L,np.inf); h.addVars(N+N*L,np.zeros(N+N*L),ub); inf=np.inf
        for u in range(L):
            for k in range(N):
                for sg in (1,-1): h.addRow(-inf,0.,3,np.array([c0+k,pi(k,u),c0+N+N*u+k],np.int32),np.array([sg,-sg,-1.]))
            w=np.nonzero(mem[u]!=v)[0]; h.addRow(-inf,0.,len(w)+N,np.array(list(w)+[c0+N+N*u+k for k in range(N)],np.int32),np.array([-1.]*len(w)+[1.]*N))
        s.ex.append((c0,v))
    def solve(s,c):
        h,T,mem,pi,nv,nz,n=s.B; N=s.N; g=np.zeros(nv)
        for (x,y),k in zip(s.E,c): g[pi(k,x)]+=1; g[pi(k,y)]-=1
        for v,sd in enumerate(s.side):
            if sd==1: g[:nz]-=.5*mem[v]; g[[pi(k,v) for k in range(N)]]+=.5
            else: g[:nz]-=.5*(1-mem[v]); g[[pi(k,n+1) for k in range(N)]]+=.5; g[[pi(k,v) for k in range(N)]]-=.5
        h.changeColsCost(nv,np.arange(nv,dtype=np.int32),-g); h.run(); x=np.array(h.getSolution().col_value); return g@x[:nv],x
def run(cg,c,maxit,rng,t1):
    h,T,mem,pi,nv,nz,n=cg.B; N=cg.N; hd=np.array([[bin(a^b).count('1') for a in T] for b in T])
    for it in range(maxit):
        v,x=cg.solve(c)
        if v<1e-7: return 'ZERO',it,v,x
        sup=[i for i in range(nz) if x[i]>1e-8]; m=len(sup)
        if m>11 or time.process_time()>t1: return 'STOP',it,v,x
        P0=np.array([[x[pi(k,l)] for k in range(N)] for l in range(n+2)]); z=x[sup]; W=np.array(list(itertools.product((0,1),repeat=m)))
        d=np.array([[0.]*len(W)]*(n+2))
        for l in range(n+2): d[l]=(W!=mem[l][sup])@z
        vals=[sorted(set(np.round(P0[:,k],9))) for k in range(N)]; Q=np.array(list(itertools.product(*vals)))
        if len(Q)>4000: Q=Q[rng.permutation(len(Q))[:4000]]
        dist=np.abs(Q[:,None,:]-P0[None]).sum(2); viol=np.full(len(W),9.)
        for i0 in range(0,len(Q),500): viol=np.minimum(viol,(dist[i0:i0+500][:,:,None]-d[None]).max(1).min(0))
        o=np.argsort(-viol); added=0
        for i in o[:12]:
            if viol[i]<1e-7: break
            if ext_lp(P0,d[:,i],N,P0[n+1])>1e-7:
                near=hd[:,sup]+rng.random((nz,m))*.5; cg.add(W[i][near.argmin(1)].astype(float)); added+=1
                if added>=3: break
        if not added: return 'EXT1',it,v,x
    return 'MAXIT',maxit,v,x
if __name__=='__main__':
    N=int(sys.argv[1]);cap=float(sys.argv[2]);sh=tuple(map(int,sys.argv[3].split(',')));mi=int(sys.argv[4]) if len(sys.argv)>4 else 40; side,E=theta(sh); C=colourings(E,N); B=build(side,E,N); rng=np.random.default_rng(0); t0=time.process_time(); R=[]
    todo=[c for c in C if solve(B,side,E,c,N)[0]>1e-7]; print('shape',sh,'N',N,'colourings',len(C),'pairwise positive',len(todo),flush=True); cg=None; left=0
    for c in todo:
        if time.process_time()-t0>cap: left+=1; continue
        cg=CG(side,E,N) if cg is None or len(cg.ex)>60 else cg; st,it,v,x=run(cg,c,mi,rng,t0+cap); row=[st,it,round(float(v),4),len(cg.ex)]
        if st=='EXT1':
            T=[cg.B[1][i] for i in range(cg.B[5]) if x[i]>1e-8]; row.append(len(T))
            if len(T)<=8: w,q,lab=cube(side,E,c,N,T); row.append(round(float(w),4)); R.append((w,len(T),sh,side,E,c,T,q,lab))
        print(c,row,flush=True)
    print('RESULT cutgen',sh,'N',N,'untouched',left,round(time.process_time()-t0,1),'s'); 
    if R: pickle.dump(R,open(f'cg_{N}_{"".join(map(str,sh))}.pkl','wb'))
