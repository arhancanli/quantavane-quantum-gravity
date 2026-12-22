"""Which coloured reverse-pair graphs can occur at all with full budgets?  max delta: every edge has p_k(x)-p_k(y) >= delta, a'(x) <= 2 delta, a(y) <= 2 delta, |z|=1.
delta=0 with cuts = the graph cannot occur in any cube (NUMERICAL).  usage feas.py N cpu name:edges...  (edges as u-v, vertex 0 is of Y type, sides alternate)"""
import sys,time; import cutgen as cgm; from cutgen import *
class FG(CG):
    def __init__(s,side,E,N,c):
        super().__init__(side,E,N); h,T,mem,pi,nv,nz,n=s.B; inf=np.inf; s.dl=h.getNumCol(); h.addVar(0.,1.); h.changeColCost(s.dl,-1.)
        h2=nv+1
        for (x,y),k in zip(E,c): h.addRow(0.,inf,3,np.array([pi(k,x),pi(k,y),s.dl],np.int32),np.array([1.,-1.,-1.]))
        for v,sd in enumerate(side):
            if sd==1: w=np.nonzero(mem[v])[0]; ks=[pi(k,v) for k in range(N)]; h.addRow(-inf,0.,len(w)+N+1,np.array(list(w)+ks+[s.dl],np.int32),np.array([1.]*len(w)+[-1.]*N+[-2.]))
            else: w=np.nonzero(mem[v]==0)[0]; ks=[pi(k,n+1) for k in range(N)]+[pi(k,v) for k in range(N)]; h.addRow(-inf,0.,len(w)+2*N+1,np.array(list(w)+ks+[s.dl],np.int32),np.array([1.]*len(w)+[-1.]*N+[1.]*N+[-2.]))
    def solve(s,c): s.B[0].run(); x=np.array(s.B[0].getSolution().col_value); return x[s.dl],x
def graph(es):
    adj={};
    for a,b in es: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    side=[None]*len(adj); side[0]=1; st=[0]
    while st:
        a=st.pop()
        for b in adj[a]:
            if side[b] is None: side[b]=1-side[a]; st.append(b)
    return side,[(a,b) if side[a]==0 else (b,a) for a,b in es]
def broom(L):   # two degree-3 ends joined by a path of length L
    es=[(0,1),(0,2)]; cur=0; nx=3
    for _ in range(L): es.append((cur,nx)); cur=nx; nx+=1
    return es+[(cur,nx),(cur,nx+1)]
def spider(*arms):
    es=[];nx=1
    for L in arms:
        cur=0
        for _ in range(L): es.append((cur,nx)); cur=nx; nx+=1
    return es
def path(L): return [(i,i+1) for i in range(L)]
def cyc(L): return [(i,(i+1)%L) for i in range(L)]
if __name__=='__main__':
    N=int(sys.argv[1]); cap=float(sys.argv[2]); t0=time.process_time(); rng=np.random.default_rng(0)
    for s in sys.argv[3:]:
        es=eval(s); side,E=graph(es); C=colourings(E,N); ok=[];z=0;oth=[]; t1=time.process_time()
        for c in C:
            if time.process_time()-t1>cap: oth.append('time'); break
            f=FG(side,E,N,c); st,it,v,x=run(f,c,40,rng,t1+cap)
            if st=='ZERO': z+=1
            elif st=='EXT1': ok.append((round(v,4),c,sum(x[:f.B[5]]>1e-8)))
            else: oth.append(st)
        print('RESULT feas N',N,s,'edges',E,'colourings',len(C),'impossible',z,'one-point-extendable',len(ok),'other',len(oth),oth[:1],[o for o in ok[:4]],round(time.process_time()-t0,1),flush=True)
