"""Second, independent program for theta(2,4,4), odd unit stars, 5 terminals: SAT enumeration over ALL 16^9 labellings (no use of the reduction in enum244.cpp), own matching and ownership code.
1. every listed graph obeys the ownership rule; 2. the labellings with different labels on every edge that no listed graph settles are exactly the images of left244.txt; 3. the realising graphs match S - g b_AB."""
import sys,json,itertools,os; from pysat.solvers import Solver
from cand import mincut
EI=[(0,0),(1,0),(0,1),(2,1),(2,2),(1,2),(0,3),(3,3),(3,4),(1,4)]; Js=[J for J in range(1,32) if bin(J).count('1')%2]; mj={J:[2*bin(J&X).count('1')>bin(J).count('1') for X in range(32)] for J in Js}
W=lambda o:([u for u in range(4) if not o>>u&1],[v for v in range(5) if o>>(4+v)&1])
def nu(E,Wu,Wv):
    best=9
    for k in range(1<<len(Wu)):
        S={u for i,u in enumerate(Wu) if k>>i&1}; R={v for u,v in E if u in Wu and u not in S and v in Wv}; best=min(best,len(S)+len(R))
    return best
def owned(net,cap):
    own={}
    def put(k,seen):
        for s in net[k]:
            if s in seen: continue
            seen.add(s); have=[e for e,q in own.items() if q==s]
            if len(have)<cap[s]: own[k]=s; return True
            for e in have:
                if put(e,seen): own[k]=s; return True
        return False
    return all(put(k,set()) for k in range(len(net)))
sU=[s for k in (2,3,4) for s in itertools.combinations(range(4),k)]; sV=[s for k in (2,3,4,5) for s in itertools.combinations(range(5),k)]
def cheap(E):
    B=[(P,R) for P in sU for R in sV if all((u,v) in E for u in P for v in R)]
    for k in (0,1,2):
        for bs in itertools.combinations(B,k):
            cov={(u,v) for P,R in bs for u in P for v in R}; net=[(('u',u),('v',v)) for u,v in E-cov]; cap={('u',i):1 for i in range(4)}|{('v',i):1 for i in range(5)}
            for j,(P,R) in enumerate(bs): cap['h',j]=min(len(P),len(R)); net+=[(('u',u),('h',j)) for u in P]+[(('h',j),('v',v)) for v in R]
            if len(net)<=sum(cap.values()) and owned(net,cap): return True
    return False
gs=[{(e//5,e%5) for e in range(20) if int(l)>>e&1} for l in open('used244.txt')]; print('listed graphs',len(gs),'all obey the ownership rule:',all(cheap(E) for E in gs),flush=True)
s=Solver('cadical153'); c=itertools.count(1); sel=[{J:next(c) for J in Js} for _ in range(9)]; f=[[next(c) for X in range(32)] for _ in range(9)]
for x in range(9):
    s.add_clause(list(sel[x].values()))
    for a,b in itertools.combinations(Js,2): s.add_clause([-sel[x][a],-sel[x][b]])
    for J in Js:
        for X in range(32): s.add_clause([-sel[x][J],f[x][X] if mj[J][X] else -f[x][X]])
for u,v in EI:
    for J in Js: s.add_clause([-sel[u][J],-sel[4+v][J]])
tI=[nu(EI,*W(o)) for o in range(512)]; z={}
for E in gs:
    cl=[]
    for o in range(512):
        if nu(E,*W(o))!=tI[o] or nu(E,*W(511^o))!=tI[511^o]:                   # 15 splits X | rest instead of 30 regions: the pattern of T-X is the complement
            for X in range(1,16):
                if (X,o) not in z:
                    z[X,o]=next(c)
                    for x in range(9): s.add_clause([-z[X,o],f[x][X] if o>>x&1 else -f[x][X]])
                cl.append(z[X,o])
    s.add_clause(cl)
au=[(0,1,2,3,4,5,6,7,8),(0,1,3,2,4,7,8,5,6),(1,0,2,3,4,6,5,8,7),(1,0,3,2,4,8,7,6,5)]
def images(L):
    for p in itertools.permutations(range(5)):
        M=[sum(1<<p[j] for j in range(5) if J>>j&1) for J in L]
        for a in au: yield tuple(M[a[i]] for i in range(9))
found=set()
while s.solve():
    m=set(x for x in s.get_model() if x>0); L=tuple(next(J for J in Js if sel[x][J] in m) for x in range(9)); I=set(images(L)); found.add(min(I))
    for M in I: s.add_clause([-sel[x][M[x]] for x in range(9)])
exc={tuple(map(int,l.split())) for l in open('left244.txt')}; print('SAT: classes not settled by one graph',len(found),'; same as left244.txt:',found=={min(images(L)) for L in exc},flush=True)
n=T=0
for l in open('graphs244.jsonl'):
    r=json.loads(l); T+=1; J=r['J']
    if r['status']!='realisable' or not r.get('exact39'): print('OPEN CASE',J,r['status'],r.get('lo')); continue
    ed=r['edges']; V=max(max(e[:2]) for e in ed)+1; ok=tuple(J) in exc
    for X in range(32):
        o=sum(mj[J[i]][X]<<i for i in range(9)); wu,wv=W(o); star=sum(min(bin(j&X).count('1'),bin(j).count('1')-bin(j&X).count('1')) for j in J); A=star+9-len(wu)-len(wv)+2*nu(EI,wu,wv); Y=star+bin(o).count('1')
        on=[2+i for i in range(5) if X>>i&1]; off=[2+i for i in range(5) if not X>>i&1]; ok&=mincut(V,ed,[0]+on,[1]+off)==2*r['D']*A and (X==0 or mincut(V,ed,on,[0,1]+off)==2*r['D']*Y)
    n+=ok
    if not ok: print('MISMATCH',J)
print('RESULT exceptional classes realised and matching the formula:',n,'of',len(exc),'(finished cases:',T,')')
