"""Exact counts of crossing families on 7 parties A,B,1..5 up to S_5 x (A<->B). Separating negative AZ is the subset Z of {1..5}; AZ, AZ' cross iff Z, Z' incomparable."""
import itertools
from collections import Counter
T=5; full=31
perms=list(itertools.permutations(range(T)))
tab=[]
for p in perms:
    a=[sum(1<<p[i] for i in range(T) if Z>>i&1) for Z in range(32)]
    tab.append(a); tab.append([full^a[Z] for Z in range(32)])     # A<->B sends Z to its complement
inc=lambda x,y:(x&~y) and (y&~x)
prop=range(1,31); adj={x:{y for y in prop if inc(x,y)} for x in prop}
tot=Counter();orb=Counter()
def ext(cl,cand):
    if cl:
        tot[len(cl)]+=1; k=tuple(sorted(cl))
        if min(tuple(sorted(a[z] for z in k)) for a in tab)==k: orb[len(cl)]+=1
    for x in sorted(cand): ext(cl+[x],{y for y in cand&adj[x] if y>x})
ext([],set(prop))
print('separating only: antichains of proper subsets by size: all',dict(tot)); print('   orbits under S5 x Z2',dict(orb),'orbits of size>=3:',sum(v for k,v in orb.items() if k>=3))
# maximal antichains among size>=3
# all kinds: splits of 7 points = nonempty subsets of 6 points (B excluded): masks over A=bit5,1..5
def cr(x,y): return bool(x&y) and bool(x&~y) and bool(y&~x) and (x|y)!=63+0*0 or (bool(x&y) and bool(x&~y) and bool(y&~x))  # B lies outside both, so the 4th atom is never empty
sp=[x for x in range(1,64)]
adj2={x:{y for y in sp if x!=y and (x&y) and (x&~y) and (y&~x)} for x in sp}
def act(p,sw,x):
    a=x>>5&1; Z=sum(1<<p[i] for i in range(T) if x>>i&1); 
    if not sw: return Z|a<<5
    # swap A,B: new set has B iff a; if contains B take complement in 7 points
    return Z if not a else (full^Z)|32
tab2=[[0]+[act(p,sw,x) for x in sp] for p in perms for sw in (0,1)]
c3=o3=o3sep=0; kinds=Counter()
for x in sp:
    for y in adj2[x]:
        if y>x:
            for z in adj2[x]&adj2[y]:
                if z>y:
                    c3+=1; k=(x,y,z)
                    if min(tuple(sorted(a[v] for v in k)) for a in tab2)==k: o3+=1; kinds[sum(v>>5&1 for v in k)]+=1
print('any kind: pairwise crossing triples',c3,'orbits',o3,'orbits by number of separating members',dict(kinds))
