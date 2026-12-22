"""Test of Theorem B (QG1_LANE3.md). Own min cuts by enumeration, exact integers. For each random graph with g>0 whose wedge interior I=G[K-{A,B}] has at most one
loop per component, an LP must find c' <= c, changed only on edges inside K, with S'=S-g b_AB for EVERY region. Also tests inequality (*) for every admissible R.
Control: the same LP on interiors with two loops (must fail sometimes) and on the Ju-Czech graph (must fail)."""
import sys,itertools,time; import numpy as np
from scipy.optimize import linprog
class Gr:
    def __init__(s,t,ni,ed):                           # vertices 0=A,1=B,2..t+1 terminals, then ni inner; ed {(i,j):int}
        s.t,s.ni,s.n=t,ni,t+2+ni; s.ed={k:v for k,v in ed.items() if v>0}; s.E=sorted(s.ed); s.c=np.array([s.ed[e] for e in s.E],np.int64)
        N=1<<(s.n-1); a=np.arange(N,dtype=np.int64)     # last terminal (index t+1) is the purifier: side 0 always
        s.free=[v for v in range(s.n) if v!=t+1]; s.side=np.zeros((N,s.n),np.int8)
        for b,v in enumerate(s.free): s.side[:,v]=(a>>b)&1
        s.D=np.stack([s.side[:,i]!=s.side[:,j] for i,j in s.E],1); s.reg=a&((1<<(t+1))-1); s.w=s.D@s.c
        s.S=np.full(1<<(t+1),10**9,np.int64); np.minimum.at(s.S,s.reg,s.w); s.S[0]=0; s.sep=(s.reg&1)!=(s.reg>>1&1); s.tight=s.w==s.S[s.reg]
        s.g2=int(s.S[1]+s.S[2]-s.S[3])
        k=np.nonzero(s.tight&(s.reg==3))[0]; s.K=s.side[k].min(0).astype(bool)   # smallest min cut of AB
    def loops(s):                                      # max over components of (edges - vertices + 1) of I
        V=[v for v in range(s.n) if s.K[v] and v>1]; p={v:v for v in V}
        def f(x):
            while p[x]!=x: x=p[x]
            return x
        ee=[(i,j) for i,j in s.E if i in p and j in p]
        for i,j in ee: p[f(i)]=f(j)
        r={}
        for v in V: r.setdefault(f(v),[0,0])[0]+=1
        for i,j in ee: r[f(i)][1]+=1
        return max([e-v+1 for v,e in r.values()],default=0),len(ee)
    def extract(s):
        ins=np.array([s.K[i] and s.K[j] for i,j in s.E]); T=s.S.astype(float).copy()
        for m in range(1,len(T)):
            if (m&1)!=(m>>1&1): T[m]-=s.g2/2
        # variables x=c-c' on inside edges; cut row: D x <= w-T, equality of S' needs T reached: automatically since some tight cut must have D x = w-T
        idx=np.nonzero(ins)[0]; Di=s.D[:,idx].astype(float); rhs=s.w-T[s.reg]; Du,first=np.unique(np.column_stack([Di,rhs]),axis=0,return_index=True); 
        keep=np.nonzero(s.reg[first]>0)[0]; A=Du[keep,:-1]; b=Du[keep,-1]
        eq=[]; beq=[]                                   # S'(X)=T(X): force all separated tight cuts to lose at least g -> use one inequality per separated region on tight cuts: every tight cut loses exactly g
        tt=np.nonzero(s.tight&s.sep)[0]; Aeq=np.unique(Di[tt],axis=0); 
        r=linprog(np.ones(len(idx)),A_ub=A,b_ub=b,A_eq=Aeq,b_eq=np.full(len(Aeq),s.g2/2),bounds=[(0,float(s.c[i])) for i in idx],method='highs') if len(idx) else None
        return r is not None and r.status==0
    def star(s,rg,tries=6):                            # inequality (*) for random admissible R and random tight cuts, exact integers; returns number tested, violations
        In=[v for v in range(s.n) if s.K[v] and v>1]; ok=bad=0; adj={}
        for (i,j),c in zip(s.E,s.c): adj[i,j]=adj[j,i]=int(c)
        if (0,1) in adj: return 0,0
        for bits in range(1<<len(In)):
            R={v for b,v in enumerate(In) if bits>>b&1}; Q=set(In)-R
            if any((0,y) in adj for y in Q) or any((x,1) in adj for x in R): continue
            Dd=[(x,y,adj[x,y]) for x in R for y in Q if (x,y) in adj]; comps=[]
            for P in (R,Q):
                left=set(P)
                while left:
                    st=[left.pop()]; C=set(st)
                    while st:
                        z=st.pop(); nb={q for q in left if (z,q) in adj}; left-=nb; C|=nb; st+=nb
                    comps.append((P is R,C))
            tt=np.nonzero(s.tight&s.sep)[0]; sd=s.side[tt].copy(); fl=sd[:,0]==0; sd[fl]=1-sd[fl]   # A side = 1
            for _ in range(tries):
                tot=0
                for isR,C in comps:
                    z=sd[rg.integers(len(sd))]
                    tot+=sum(c for x,y,c in Dd if (x if isR else y) in C and z[x]==0 and z[y]==1)
                ok+=1; bad+=s.g2>2*(sum(c for *_,c in Dd)-tot)
        return ok,bad
def rnd(rg,t,extra):
    k=rg.integers(3,7); o=rg.integers(0,3); ni=k+o; b=t+2; ed={}; I=[b+i for i in range(k)]; O=[b+k+i for i in range(o)]
    side=rg.integers(0,2,k); cand=[(i,j) for i in range(k) for j in range(i+1,k) if side[i]!=side[j] or rg.random()<.3]; rg.shuffle(cand); p=list(range(k)); cyc=[0]*k
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for i,j in cand:
        a,c=f(i),f(j)
        if a!=c and cyc[a]+cyc[c]<=1+extra: p[a]=c; cyc[c]+=cyc[a]
        elif a==c and cyc[a]<1+extra: cyc[a]+=1
        else: continue
        ed[(I[i],I[j])]=int(rg.integers(1,3))
    deg=lambda v: sum(c for e,c in ed.items() if v in e)
    for i in range(k): 
        d=deg(I[i]); ed[(int(side[i]),I[i])]=max(0,int(d-1+rg.integers(0,2)))
        tg=list(range(2,t+2))+O; w=max(1,int(rg.integers(1,3)))
        for _ in range(w): z=int(rg.choice(tg)); e=(min(z,I[i]),max(z,I[i])); ed[e]=ed.get(e,0)+1
    for z in O:
        for j in rg.choice(np.arange(2,t+2),size=min(t,int(rg.integers(2,5))),replace=False): ed[(int(j),z)]=int(rg.integers(1,3))
    return Gr(t,ni,ed)
if __name__=='__main__':
    secs=float(sys.argv[1]); rg=np.random.default_rng(int(sys.argv[2])); st={}
    for extra in (0,1):
        t0=time.time()
        while time.time()-t0<secs:
            G=rnd(rg,int(rg.integers(3,6)),extra)
            if G.g2<=0: continue
            L,ne=G.loops(); key=('<=1 loop' if L<=1 else '2+ loops',); r=st.setdefault(key,dict(n=0,withD=0,extracted=0,star=0,starbad=0)); r['n']+=1; r['withD']+=ne>=2; r['extracted']+=G.extract()
            if r['star']<400000: a,b=G.star(rg); r['star']+=a; r['starbad']+=b
    for k,v in st.items(): print(k,v)
    sys.path[:0]=['.']; from bellx import G7
    inner,edges=G7; nm=dict(zip('ABCDEFGO',range(8))); nm.update({x:8+i for i,x in enumerate(inner)}); G=Gr(6,len(inner),{tuple(sorted((nm[u],nm[v]))):w for u,v,w in edges}); print('Ju-Czech: 2g',G.g2,'loops,edges in I',G.loops(),'extracted',G.extract(),'(*) tests,violations',G.star(rg,2))
