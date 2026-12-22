"""Second, independent program for Theorem Q(3,3,3) (pure Python, own matching and ownership code; shares no code with enum333.cpp).
1. every graph in the list is a union of single edges and at most 2 bicliques obeying the ownership rule; 2. every labelling of theta(3,3,3) by odd unit stars on 5 terminals is settled by
   Lemma P, by equal labels on an edge, by one listed graph, or belongs to one of the listed exceptional classes; 3. the realising graph of each exceptional class has the right 63 min cuts."""
import sys,itertools,json
EI=[(0,0),(0,1),(0,2),(1,0),(1,3),(2,1),(2,3),(3,2),(3,3)]; gs=[int(x) for x in open('u333_used.txt')]; edges=lambda G:{(e//4,e%4) for e in range(16) if G>>e&1}
def nu(E,Wu,Wv):                                          # vertex-cover form (Koenig): min over covers inside W
    best=9
    for k in range(1<<len(Wu)):
        S={u for i,u in enumerate(Wu) if k>>i&1}; R={v for u,v in E if u in Wu and u not in S and v in Wv}; best=min(best,len(S)+len(R))
    return best
def owned(net,cap):                                       # brute force orientation by search
    net=sorted(net,key=lambda e:cap[e[0]]+cap[e[1]]); 
    def go(i):
        if i==len(net): return True
        for s in net[i]:
            if cap[s]:
                cap[s]-=1; r=go(i+1); cap[s]+=1
                if r: return True
        return False
    return go(0)
sub=[s for k in (2,3,4) for s in itertools.combinations(range(4),k)]
def cheap(E):
    B=[(P,R) for P in sub for R in sub if all((u,v) in E for u in P for v in R)]
    for k in (0,1,2):
        for bs in itertools.combinations(B,k):
            cov={(u,v) for P,R in bs for u in P for v in R}; net=[(('u',u),('v',v)) for u,v in E-cov]; cap={('u',i):1 for i in range(4)}|{('v',i):1 for i in range(4)}
            for j,(P,R) in enumerate(bs): cap['h',j]=min(len(P),len(R)); net+=[(('u',u),('h',j)) for u in P]+[(('h',j),('v',v)) for v in R]
            if len(net)<=sum(cap.values()) and owned(net,cap): return bs
    return None
assert all(cheap(edges(G)) is not None for G in gs); print('graphs checked for the ownership rule:',len(gs),flush=True)
W=lambda o:([u for u in range(4) if not o>>u&1],[v for v in range(4) if o>>(4+v)&1]); tI=[nu(EI,*W(o)) for o in range(256)]; good=[bytes(nu(edges(G),*W(o))==tI[o] for o in range(256)) for G in gs]
chord=[o for o in range(256) if nu(EI+[(0,3)],*W(o))!=tI[o]]; assert [W(o) for o in chord]==[([0],[3])]; print('Lemma P: the chord changes nu only on W = {p,q}')
Js=[J for J in range(1,32) if bin(J).count('1')%2]; mj={J:[2*bin(J&X).count('1')>bin(J).count('1') for X in range(32)] for J in Js}
exc=[tuple(map(int,l.split())) for l in open('left333_M.txt')]                  # order u0..u3 v0..v3
img=set()
for L in exc:
    for p in itertools.permutations(range(5)):
        f=lambda J: sum(1<<p[j] for j in range(5) if J>>j&1); M=[f(J) for J in L]
        for s in itertools.permutations(range(3)):
            img.add((M[0],M[1+s[0]],M[1+s[1]],M[1+s[2]],M[4+s[0]],M[4+s[1]],M[4+s[2]],M[7])); img.add((M[7],M[4+s[0]],M[4+s[1]],M[4+s[2]],M[1+s[0]],M[1+s[1]],M[1+s[2]],M[0]))
cnt=dict(total=0,one=0,exc=0); mtf=list(range(len(gs)))
for size in (1,2,3,4):                                    # the region with W = {p,q}, up to renaming terminals: all sizes, not only pairs
    X0=(1<<size)-1; T1=[J for J in Js if mj[J][X0]]; T0=[J for J in Js if not mj[J][X0]]
    if size in (3,4): continue                            # complement of size 2, 1 together with the exchange of the two sides (img contains both)
    paths=lambda p,q:[(a,b) for a in T0 if a!=p for b in T1 if b!=q and b!=a]
    for p in T0:
        for q in T1:
            pt=[[mj[p][X]|mj[q][X]<<7 for X in range(1,31)]]; PP=[((a,b)) for a,b in paths(p,q)]; col=[[[mj[b][X]<<(1+i)|mj[a][X]<<(4+i) for X in range(1,31)] for a,b in PP] for i in range(3)]
            for i,(a0,b0) in enumerate(PP):
                x0=[s|t for s,t in zip(pt[0],col[0][i])]
                for j in range(i,len(PP)):
                    x1=[s|t for s,t in zip(x0,col[1][j])]
                    for k in range(j,len(PP)):
                        cnt['total']+=1; x2={s|t for s,t in zip(x1,col[2][k])}
                        for z,g in enumerate(mtf):
                            G=good[g]
                            if all(G[o] for o in x2):
                                cnt['one']+=1
                                if z: mtf.insert(0,mtf.pop(z))
                                break
                        else:
                            L=(p,b0,PP[j][1],PP[k][1],a0,PP[j][0],PP[k][0],q); assert L in img,L; cnt['exc']+=1
print('labellings (paths unordered)',cnt,flush=True)
from cand import mincut
n=0
for l in open('graphs333.jsonl'):
    r=json.loads(l); N=6
    if r['status']!='realisable' or tuple(r['J']) not in exc: print('open case',r['J'],r['status']); continue
    ed=r['edges']; V=max(max(e[:2]) for e in ed)+1
    # target recomputed from the wedge formula, not from the stored vector
    J=r['J']; ok=True
    for X in range(32):
        o=sum(mj[J[i]][X]<<i for i in range(8)); wu,wv=W(o); star=sum(min(bin(j&X).count('1'),bin(j).count('1')-bin(j&X).count('1')) for j in J); A=star+8-len(wu)-len(wv)+2*nu(EI,wu,wv); Y=star+bin(o).count('1')
        on=[2+i for i in range(5) if X>>i&1]; off=[2+i for i in range(5) if not X>>i&1]
        ok&=mincut(V,ed,[0]+on,[1]+off)==2*r['D']*A and (X==0 or mincut(V,ed,on,[0,1]+off)==2*r['D']*Y)
    print(J,'63 regions match the formula S - g b_AB:',ok); n+=ok
print('RESULT exceptional classes realised:',n,'of',len(exc))
