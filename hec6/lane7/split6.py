"""As split5.py, plus controls with smaller cones. usage: seed secs ninner mode  (mode hec5 | oneside: S2 modular | Ronly: modular + S_R(X), R on the five terminals)"""
import sys
src=open('split5.py').read(); pre,loop=src.split('best=0;starts=0')
mode0=sys.argv[4]; sys.argv[4]='hec5'; exec(pre); mode=mode0
if mode=='oneside':
    # S2 = B-tau Bell pairs only
    B=np.zeros((32,5)); 
    for X in range(32):
        for i in range(5): B[X,i]=X>>i&1
    Eq=np.zeros((M,37)); 
    for X in range(M):
        if X!=full: Eq[X,(full^X)-1]+=1
        Eq[X,31:36]=B[X]; Eq[X,36]=1
    Aub=sp.csr_matrix(np.hstack([-A,np.zeros((nf,6))])); nv=37; bnd=[(None,None)]*31+[(0,None)]*5+[(None,None)]; nr=nf
if mode=='Ronly':
    # S_R in HEC_4 (terminals 0..4, 4 purifier): SA and MMI on 5 terminals = HEC_5 facets restricted to S with party A isolated: S1(X)=S1(X^c) in T
    rows=[]
    Eq=np.zeros((M,31+10+1))
    for X in range(M):
        if X not in(0,full): Eq[X,min(X,full^X)-1+0]+=1
        for i in range(5): Eq[X,31+i]=X>>i&1; Eq[X,36+i]=1-(X>>i&1)
        Eq[X,41]=1
    A2=np.zeros((nf,31))
    for m in range(1,32):
        if m!=full: A2[:,min(m,full^m)-1]+=A[:,m-1]
    Aub=sp.csr_matrix(np.hstack([-A2,np.zeros((nf,11))])); nv=42; bnd=[(None,None)]*31+[(0,None)]*10+[(None,None)]; nr=nf
if mode!='hec5':
    c0=np.zeros(nv); c0[-1]=-1
    def member(F):
        r=linprog(c0,A_ub=Aub,b_ub=np.zeros(nr),A_eq=Eq,b_eq=F,bounds=bnd,method='highs')
        if r.status!=0: return None,None
        return r.x[-1],-r.eqlin.marginals
# dense structured starts
loop=loop.replace("c/=c.sum(); last=1","""
    if starts%2:
        c=np.zeros(E)
        for k,(a,b) in enumerate(ed):
            if (a,b)==(0,1): continue
            if a<=1: c[k]=rng.integers(0,6)*(rng.random()<.6)
            elif rng.random()<.45: c[k]=rng.integers(1,3)
    c/=c.sum(); last=1""")
exec('best=0;starts=0'+loop)
