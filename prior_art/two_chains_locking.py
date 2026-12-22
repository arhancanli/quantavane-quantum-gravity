# Prior-art check, 22 Dec 2026. Claim tested: if F is a union of two chains, then {A},{B},{AZ: Z in F} has no three pairwise
# crossing members, so by the locking theorem there are weights f_pq >= 0 on the complete graph on the parties with
# S_f(R) <= S(R) for all R and equality on the locked sets; then f_AB >= g and f minus g on AB satisfies Theorem two (a)(b)(c).
# Tested here: LP feasibility of exactly that, floating point (HiGHS). Controls: three or four incomparable sets.
import itertools, random, sys
import numpy as np
from scipy.optimize import linprog
def entropies(np_, ni, E):              # parties 0..np_-1, inner after that; returns dict mask->mincut (mask over parties)
    n=np_+ni; S={}
    ea=np.array([(u,v) for u,v,_ in E]); w=np.array([c for *_,c in E],float)
    for R in range(1<<np_):
        m=(np.arange(1<<ni)<<np_)|R
        cu=((m[:,None]>>ea[:,0])^(m[:,None]>>ea[:,1]))&1
        S[R]=(cu@w).min()
    return S
def feasible(np_,S,locked):
    pairs=list(itertools.combinations(range(np_),2)); full=(1<<np_)-1
    row=lambda R:[1.0 if ((R>>p)^(R>>q))&1 else 0.0 for p,q in pairs]
    Aub=[];bub=[];Aeq=[];beq=[]
    L={min(R,full^R) for R in locked}
    for R in range(1,1<<(np_-1)):
        (Aeq if R in L else Aub).append(row(R)); (beq if R in L else bub).append(S[R])
    r=linprog(np.zeros(len(pairs)),A_ub=Aub or None,b_ub=bub or None,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs',options={'threads':1} if False else {})
    if r.status==0: return True, r.x[0]   # pair (0,1) = AB is first
    return False, None
def cross(X,Y,full): return (X&~Y) and (Y&~X) and (X&Y) and (full&~(X|Y))
def threecross(F,full): return any(cross(a,b,full) and cross(a,c,full) and cross(b,c,full) for a,b,c in itertools.combinations(F,3))
rng=random.Random(20261222)
def rgraph(np_,ni):
    E=[]
    for u in range(np_+ni):
        for v in range(u+1,np_+ni):
            if u<np_ and v<np_: continue
            if rng.random()<.55: E.append((u,v,rng.randint(1,6)))
    return E
def chain(t):
    o=list(range(t)); rng.shuffle(o); c=[0]
    for x in o: c.append(c[-1]|(1<<x))
    return c
def run(kind,t,N):
    ok=bad=pos=lowfab=skip=0
    np_=t+2; full=(1<<np_)-1
    while ok+bad<N:
        G=rgraph(np_,4)
        if not G: continue
        S=entropies(np_,4,G); g=(S[1]+S[2]-S[3])/2
        if g<=0: continue
        if kind=='two':  F=[1|(z<<2) for z in chain(t)+chain(t)]
        elif kind=='gen':                                   # maximal random 3-cross-free family, any regions
            F=[]; al=list(range(1,1<<(np_-1))); rng.shuffle(al)
            for R in al[:40]:
                if not threecross(F+[R],full): F.append(R)
        else:                                               # control: all AZ with |Z|=2
            F=[1|(sum(1<<i for i in z)<<2) for z in itertools.combinations(range(t),2)]
        if kind!='ctl': assert not threecross(list({1,2,*F}),full)
        r,fab=feasible(np_,S,{1,2,*F})
        ok+=r; bad+=not r
        if r and fab<g-1e-7: lowfab+=1
    print(f'{kind} t={t}: feasible {ok}, infeasible {bad}, f_AB<g {lowfab}',flush=True)
for t,N in ((4,400),(5,150)): 
    for k in ('two','gen','ctl'): run(k,t,N)
# the paper's four-region example, nine parties: A=1111, B=0000, T=0..7
lab=[4,11,5,1,6,2,12,8]; A,B=0,1
cube="0-1 0-2 0-8 1-3 1-5 2-3 2-6 3-7 3-11 4-5 4-6 4-12 5-7 6-7 8-9 8-12 9-11 11-15 12-13 13-15".split()
np_=10; inner=[v for v in range(16) if v not in(0,15)]; pos={v:np_+i for i,v in enumerate(inner)}; pos[15]=0; pos[0]=1
E=[(pos[int(a)],pos[int(b)],1) for a,b in (e.split('-') for e in cube)]+[(pos[0],pos[4],2),(pos[7],pos[15],3)]+[(q+2,pos[lab[q]],1) for q in range(8)]
S=entropies(np_,14,E); print('example: 2g =',S[1]+S[2]-S[3])
Z=["0467","1356","0237","0245"]; M=[1|(sum(1<<int(c) for c in z)<<2) for z in Z]
for k in (2,3,4):
    print(k,'of the four sets locked, feasible:',[feasible(np_,S,{1,2,*c})[0] for c in itertools.combinations(M,k)],flush=True)
