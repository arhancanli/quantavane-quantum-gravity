# star replacement of K keeping S(AZ) for a family of Z: chain (Theorem L says always possible) vs all Z (control)
import random,itertools,sys,time
import numpy as np
from scipy.optimize import linprog
def run(seed,t,nk,no,p):
    r=random.Random(seed); n=2+t+nk+no
    Tm=list(range(2,2+t)); inn=list(range(2+t,n)); c={}
    for i,j in itertools.combinations(range(n),2):
        if i in Tm and j in Tm: continue
        if r.random()<p: c[i,j]=r.randint(1,4)
    if (0,1) in c: del c[0,1]
    def cost(W): return sum(w for (i,j),w in c.items() if ((W>>i)^(W>>j))&1)
    def S(X):
        b=sum(1<<x for x in X); return min((cost(b|sum(1<<v for v in s)),len(s),s) for k in range(len(inn)+1) for s in itertools.combinations(inn,k))
    s0=S([0,1]); g=(S([0])[0]+S([1])[0]-s0[0])/2
    if g<=0: return None
    K={0,1}|set(s0[2])
    if len(K)<3: return None
    cin=[(i,j,w) for (i,j),w in c.items() if i in K and j in K]
    bd=[((i,j) if i in K else (j,i))+(w,) for (i,j),w in c.items() if (i in K)!=(j in K)]
    out=[(i,j,w) for (i,j),w in c.items() if i not in K and j not in K]
    m=len(bd)
    if m>9 or m<2: return None
    Al=[];bl=[]
    kin=[v for v in K if v>1]
    for k in range(len(kin)+1):
        for s in itertools.combinations(kin,k):
            U={0}|set(s); ci=sum(w for i,j,w in cin if (i in U)!=(j in U))
            for sg in itertools.product((0,1),repeat=m):
                cap=ci+sum(w for (u,z,w),q in zip(bd,sg) if q!=(u in U))
                # g + sum_{q=0} fA + sum_{q=1}(w-fA) <= cap
                Al.append([1 if q==0 else -1 for q in sg]); bl.append(cap-g-sum(w for (u,z,w),q in zip(bd,sg) if q))
    ov=[v for v in inn if v not in K]
    SA={}
    def rows(Z):
        SA[Z]=S([0]+list(Z))[0]; R=[];b=[]
        for k in range(len(ov)+1):
            for s in itertools.combinations(ov,k):
                W=set(Z)|set(s); o=sum(w for i,j,w in out if (i in W)!=(j in W))
                # o + g + sum_{z notin W} fA + sum_{z in W}(w-fA) >= S
                R.append([1 if z in W else -1 for u,z,w in bd]); b.append(o+g+sum(w for u,z,w in bd if z in W)-SA[Z])
        return R,b
    def solve(fam):
        A=list(Al);b=list(bl)
        for Z in fam:
            R,q=rows(Z);A+=R;b+=q
        x=linprog(np.zeros(m),A_ub=np.array(A,float),b_ub=np.array(b,float)+1e-9,bounds=[(0,w) for u,z,w in bd],method='highs')
        return x.status,(x.x if x.status==0 else None)
    perm=Tm[:]; r.shuffle(perm); chain=[tuple(sorted(perm[:k])) for k in range(1,t)]
    sc,f=solve(chain); allZ=[Z for k in range(1,t) for Z in itertools.combinations(Tm,k)]
    sa,_=solve(allZ)
    bad=0
    if f is not None: # verify S1 directly
        for k in range(0,t+1):
            for Z in itertools.combinations(Tm,k):
                for a in ((),(0,)):
                    if not Z and not a: continue
                    v=1e9
                    for kk in range(len(ov)+1):
                        for s in itertools.combinations(ov,kk):
                            W=set(Z)|set(s); o=sum(w for i,j,w in out if (i in W)!=(j in W))
                            o+=sum((w if not a else 0)*(z in W) for u,z,w in bd) if not a else g+sum((w-f[i]) if z in W else f[i] for i,(u,z,w) in enumerate(bd))
                            v=min(v,o)
                    s=S(list(a)+list(Z))[0]
                    if v>s+1e-6: bad+=1
                    if not a and abs(v-s)>1e-6: bad+=1
                    if a and Z in chain and abs(v-s)>1e-6: bad+=1
    return sc,sa,bad
cnt=dict(tested=0,chain_ok=0,chain_infeas=0,other=0,all_infeas=0,bad=0); t0=time.time(); seed=0
while time.time()-t0<float(sys.argv[1]):
    seed+=1; x=run(seed,int(sys.argv[2]),3,1,float(sys.argv[3]))
    if x is None: continue
    cnt['tested']+=1; cnt['chain_ok']+=x[0]==0; cnt['chain_infeas']+=x[0]==2; cnt['other']+=(x[0] not in(0,2)); cnt['all_infeas']+=x[1]==2; cnt['bad']+=x[2]
print('RESULT t=%s seeds=%d'%(sys.argv[2],seed),cnt)
