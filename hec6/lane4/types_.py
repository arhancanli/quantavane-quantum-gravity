"""Type LP. Reverse-pair graph (theta), edge colouring with N colours. Coordinates of the cube = all types S subset of labels compatible with the order x<=y on edges.
max sum_e [p_k(x)-p_k(y)] - 1/2 sum_x a'(x) - 1/2 sum_y a(y), |z|=1, Lipschitz only on pairs of labels (0 and 1 included): an UPPER bound for every m.
usage: types.py N cpu a,b,c [maxcol]"""
import numpy as np,sys,time,itertools,highspy,pickle
from g3 import Prob
def theta(sh,s0=0):
    V={}; E=[]; side=[]
    def nv(s): side.append(s); return len(side)-1
    a=nv(s0); b=nv((s0+sh[0])%2)
    for L in sh:
        c=a
        for j in range(L-1): d=nv(1-side[c]); E.append((c,d)); c=d
        E.append((c,b))
    return side,[(u,v) if side[u]==0 else (v,u) for u,v in E]
def colourings(E,N):
    out=set()
    inc=[[j for j in range(i) if set(E[j])&set(E[i])] for i in range(len(E))]
    def rec(col):
        i=len(col)
        if i==len(E): out.add(tuple(col)); return
        for k in range(min(N,max(col,default=-1)+2)):
            if all(col[j]!=k for j in inc[i]): rec(col+[k])
    rec([]); return sorted(out)
def build(side,E,N,extra=()):
    n=len(side); T=[S for S in range(1,1<<n) if all(not(S>>x&1) or S>>y&1 for x,y in E)]  # type 0 (in no label) and full handled too
    T=[0]+T; nz=len(T); L=n+2      # labels 0..n-1, n = bottom, n+1 = top
    mem=np.zeros((L,nz)); 
    for i in range(n): mem[i]=[S>>i&1 for S in T]
    mem[n+1]=1; pi=lambda k,l:nz+k*L+l; pr=list(itertools.combinations(range(L),2)); D=nz+N*L; dd=lambda k,j:D+k*len(pr)+j; nv=D+N*len(pr)
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
    ub=np.full(nv,np.inf)
    for k in range(N): ub[pi(k,n)]=0
    h.addVars(nv,np.zeros(nv),ub); inf=np.inf
    h.addRow(1.,1.,nz,np.arange(nz,dtype=np.int32),np.ones(nz))
    for j,(u,v) in enumerate(pr):
        for k in range(N):
            for s in (1,-1): h.addRow(-inf,0.,3,np.array([pi(k,u),pi(k,v),dd(k,j)],np.int32),np.array([s,-s,-1.]))
        w=np.nonzero(mem[u]!=mem[v])[0]; h.addRow(-inf,0.,len(w)+N,np.array(list(w)+[dd(k,j) for k in range(N)],np.int32),np.array([-1.]*len(w)+[1.]*N))
    for k in range(N):
        for l in range(n): h.addRow(-inf,0.,2,np.array([pi(k,l),pi(k,n+1)],np.int32),np.array([1.,-1.]))
    return h,T,mem,pi,nv,nz,n
def solve(B,side,E,col,N):
    h,T,mem,pi,nv,nz,n=B; g=np.zeros(nv)
    for (x,y),k in zip(E,col): g[pi(k,x)]+=1; g[pi(k,y)]-=1
    for v,s in enumerate(side):
        if s==1:
            g[:nz]-=.5*mem[v]; g[[pi(k,v) for k in range(N)]]+=.5
        else:
            g[:nz]-=.5*(1-mem[v]); g[[pi(k,n+1) for k in range(N)]]+=.5; g[[pi(k,v) for k in range(N)]]-=.5
    h.changeColsCost(nv,np.arange(nv,dtype=np.int32),-g); h.run(); x=np.array(h.getSolution().col_value); return g@x,x
def cube(side,E,col,N,types):    # full cube LP on the coordinates 'types' (z free): exact value of the same objective with a true Lipschitz p on the whole cube
    m=len(types); P=Prob(m,N); lab=[sum((S>>i&1)<<j for j,S in enumerate(types)) for i in range(len(side))]; full=(1<<m)-1
    g=np.zeros(P.nq); Z=N*P.n
    for (x,y),k in zip(E,col): g[k*P.n+lab[x]]+=1; g[k*P.n+lab[y]]-=1
    for v,s in enumerate(side):
        l=lab[v]
        if s==1: g[Z:]-=.5*P.sz[l]; g[[k*P.n+l for k in range(N)]]+=.5
        else: g[Z:]-=.5*(1-P.sz[l]); g[[k*P.n+full for k in range(N)]]+=.5; g[[k*P.n+l for k in range(N)]]-=.5
    q=P.best(g); return g@q,q,lab
if __name__=='__main__':
    N=int(sys.argv[1]); cap=float(sys.argv[2]); sh=tuple(map(int,sys.argv[3].split(','))); side,E=theta(sh); C=colourings(E,N); t0=time.process_time()
    rng=np.random.default_rng(0); C=[C[i] for i in rng.permutation(len(C))]; B=build(side,E,N); R=[]
    for c in C:
        if time.process_time()-t0>cap: break
        v,x=solve(B,side,E,c,N); R.append((v,c,x))
    pos=[r for r in R if r[0]>1e-7]; print(f'RESULT types N={N} theta{sh} vertices={len(side)} edges={len(E)} types={B[5]} colourings={len(C)} solved={len(R)} positive={len(pos)} max={max(r[0] for r in R):.5f} {time.process_time()-t0:.1f}s',flush=True)
    pos.sort(key=lambda r:-r[0]); pickle.dump((sh,side,E,N,[(v,c,[(B[1][i],x[i]) for i in range(B[5]) if x[i]>1e-7]) for v,c,x in pos]),open(f'ty_{N}_{"".join(map(str,sh))}.pkl','wb'))
    for v,c,x in pos[:3]: print(round(v,5),c,'types used',sum(x[:B[5]]>1e-7))
