"""Second-round referee check (22 Dec 2026). Own code; numpy + scipy HiGHS (floating point, so NUMERICAL).
Test L (locking route to Theorem 2): maximise xi such that an A-B flow of value xi INSIDE the smallest minimum AB-cut K can be subtracted from
 the weights with S'(Y)>=S(Y) for all Y in T and S'(AZ)>=S(AZ)-xi for Z in F (S'(AX)<=S(AX)-xi is then automatic for every X). Claim: xi=g if F is
 a union of two chains.
Test C (Part 1 of the printed proof): feasibility of (C1) on the cube with m labels."""
import json,random,sys,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
class Gr:
    def __init__(s,t,W):            # vertices: 0=A,1=B,2..t+1 = T, rest inner
        n=len(W);s.t=t;s.W=W=np.array(W,float);P=t+2;inn=list(range(P,n))
        s.P=P
        def table(order):
            k=len(order);u=np.arange(1<<k);M=((u[:,None]>>np.arange(k))&1).astype(float)
            Wi=W[np.ix_(order,order)];d=M@Wi.sum(1)-np.einsum('ij,ij->i',M@Wi,M)
            return M,d
        def cuts(order,M,d,R):       # R = set of party vertices on the inside
            inn_=list(R);out=[p for p in range(P) if p not in R]
            a=W[np.ix_(order,out)].sum(1);b=W[np.ix_(order,inn_)].sum(1)
            return d+M@(a-b)+b.sum()+W[np.ix_(inn_,out)].sum()
        M,d=table(inn)
        v=cuts(inn,M,d,{0,1});mn=v.min();inter=np.all(M[np.abs(v-mn)<1e-9]>0,axis=0)
        kin=[inn[i] for i in range(len(inn)) if inter[i]];rest=[x for x in inn if x not in kin]
        s.kin=kin;order=kin+rest;M,d=table(order);s.S={};s.m={};s.arg={}
        for z in range(1<<t):
            Z={2+i for i in range(t) if z>>i&1}
            for sep in (0,1):
                c=cuts(order,M,d,Z|({0} if sep else set()));s.S[sep,z]=c.min()
                s.arg[sep,z]=int(c.argmin())&((1<<len(kin))-1)
                s.m[sep,z]=c.reshape(1<<len(rest),1<<len(kin)).min(0)
        s.g=(s.S[1,0]+s.S[1,(1<<t)-1]-s.S[0,(1<<t)-1])/2
        s.Mk=((np.arange(1<<len(kin))[:,None]>>np.arange(len(kin)))&1)
        s.K=[0,1]+kin
        s.slY=np.min([s.m[0,z]-s.S[0,z] for z in range(1<<t)],axis=0)
        s.E=[(i,j) for i in range(len(s.K)) for j in range(i) if W[s.K[i],s.K[j]]>0]
    def lab(s,sep):                  # membership of K-vertices in the cuts
        N=len(s.Mk);return np.hstack([np.full((N,1),sep),np.zeros((N,1),int),s.Mk])
    def L(s,F):
        slF=np.min([s.m[1,z]-s.S[1,z] for z in F],axis=0);E=s.E;ne=len(E)
        D=np.vstack([np.array([lb[:,i]!=lb[:,j] for i,j in E]).T for lb in (s.lab(0),s.lab(1))]).astype(np.int8)
        rhs=np.concatenate([s.slY,slF]);xi=np.concatenate([np.zeros(len(slF)),np.ones(len(slF))])
        cap=[(0,s.W[s.K[i],s.K[j]]) for i,j in E]
        Aeq=np.zeros((len(s.K)-1,2*ne+1))
        for e,(i,j) in enumerate(E):
            for v,sg in ((i,1),(j,-1)):
                if v!=1:
                    r=v if v==0 else v-1
                    Aeq[r,e]+=sg;Aeq[r,ne+e]-=sg
        Aeq[0,2*ne]=-1
        rows=np.arange(0,len(rhs),max(1,len(rhs)//200));c=np.zeros(2*ne+1);c[-1]=-1;c[:-1]=1e-6
        I=np.eye(ne)
        for it in range(200):
            A=np.vstack([np.hstack([D[rows],D[rows],-xi[rows,None]]),np.hstack([I,I,np.zeros((ne,1))])])
            b=np.concatenate([rhs[rows],[x[1] for x in cap]])
            r=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=np.zeros(len(Aeq)),bounds=[(0,None)]*(2*ne)+[(0,s.g)],method='highs')
            if r.status: return None
            h=r.x;viol=D@(h[:ne]+h[ne:2*ne])-rhs-xi*h[-1];bad=np.where(viol>1e-7)[0]
            if len(bad)==0:return h[-1]
            rows=np.union1d(rows,bad[np.argsort(-viol[bad])[:150]])
    def C(s,Xs,F):
        m=len(Xs);Q=1<<m;lb=[Q-1,0]+[sum(((s.arg[1,x]>>i)&1)<<k for k,x in enumerate(Xs)) for i in range(len(s.kin))]
        cQ=np.zeros((Q,Q))
        for i,j in s.E:
            if lb[i]!=lb[j]:cQ[lb[i],lb[j]]+=s.W[s.K[i],s.K[j]];cQ[lb[j],lb[i]]=cQ[lb[i],lb[j]]
        ed=[(x,x|1<<k,k) for x in range(Q) for k in range(m) if not x>>k&1]
        inner=[x for x in range(1,Q-1)];A=[];b=[]
        for u in range(1<<len(inner)):
            U={Q-1}|{inner[i] for i in range(len(inner)) if u>>i&1}
            uk=sum(1<<i for i in range(len(s.kin)) if lb[2+i] in U)
            cu=sum(cQ[x,y] for x in U for y in range(Q) if y not in U)
            A.append([-1.0*((x in U)!=(y in U)) for x,y,k in ed]);b.append(-max(s.S[1,z]-s.g-(s.m[1,z][uk]-cu) for z in F))
        for k in range(m):
            A.append([1.0*(kk==k) for x,y,kk in ed]);b.append(sum(cQ[x,y] for x in range(Q) for y in range(Q) if x>>k&1 and not y>>k&1)-s.g)
        return linprog(np.zeros(len(ed)),A_ub=np.array(A),b_ub=np.array(b)+1e-9,method='highs').status==0
def chain(t,rng):
    p=list(range(t));rng.shuffle(p);r=[0]
    for q in p:r.append(r[-1]|1<<q)
    return r
def rnd(t,k,rng):
    while 1:
        n=t+2+k;W=np.zeros((n,n))
        for i in range(n):
            for j in range(i):
                if j<t+2 and i<t+2:continue
                pr=.75 if j<2 else .5
                if rng.random()<pr:W[i,j]=W[j,i]=rng.choice([1,1,2,3]) if i>=t+2 and j<2 or j>=t+2 else rng.choice([1,1,2])
        G=Gr(t,W)
        if G.g>0 and len(G.kin)>=3:return G
rng=random.Random(20261222);out=[]
for t,k,cnt in ((3,5,150),(4,6,150),(5,7,60)):
    ok=okC=bad=0;c3=0
    for _ in range(cnt):
        G=rnd(t,k,rng);F=sorted(set(chain(t,rng)+chain(t,rng)));x=G.L(F);ok+=abs(x-G.g)<1e-6
        Xs=[rng.randrange(1<<t) for _ in range(3)];okC+=G.C(Xs,F)
        y=G.L(range(1<<t));bad+=y<G.g-1e-6
    print(f'random t={t} inner={k}: test L two chains xi=g in {ok}/{cnt}; test C feasible {okC}/{cnt}; control L with all Z: xi<g in {bad}/{cnt}',flush=True)
a='../../paper/anc/'
ex=json.load(open(a+'example_four.json'));print({k:(v if len(str(v))<120 else '...') for k,v in ex.items()})
jc=json.load(open(a+'graph_JC.json'));print({k:(v if len(str(v))<160 else str(v)[:160]) for k,v in jc.items()})
