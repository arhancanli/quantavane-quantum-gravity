# E2 counts, own code: subsets of 5 terminals up to S5 and complement (= swapping A and B)
import itertools
N=5;f=(1<<N)-1;P=list(itertools.permutations(range(N)))
pm=[[sum(1<<p[i] for i in range(N) if s>>i&1) for s in range(1<<N)] for p in P]
def inc(a,b): return a&~b and b&~a
def canon(F): return min(tuple(sorted(g)) for m in pm for g in ([m[s] for s in F],[f^m[s] for s in F]))
lev={canon((s,)) for s in range(1<<N)};k=1;tot=0;out={}
while lev:
    out[k]=len(lev); lev={canon(F+(s,)) for F in lev for s in range(1<<N) if all(inc(s,a) for a in F)};k+=1
print('incomparable families by size',out,'size>=3:',sum(v for k,v in out.items() if k>=3))
# crossing triples of bipartitions of {A,B}+5: name each by the side without B (bit5=A)
M=6;full=(1<<7)-1;reg=[s for s in range(1,1<<M)]
def cross(x,y): return x&~y and y&~x and x&y      # complement of the union always contains B
def act(s,m,sw):
    a=s>>5&1; r=m[s&31]
    if not a: return r                     # non-separating (T side)
    return 32|(f^r if sw else r)           # swapping A,B: AZ -> BZ = A(T-Z)
tr=[c for c in itertools.combinations(reg,3) if cross(c[0],c[1]) and cross(c[0],c[2]) and cross(c[1],c[2])]
seen=set();typ=[]
for c in tr:
    if c in seen: continue
    orb={tuple(sorted(act(s,m,sw) for s in c)) for m in pm for sw in(0,1)}; seen|=orb; typ.append(c)
print('crossing triples: types',len(typ),'all separating',sum(all(s>>5 for s in c) for c in typ),'with a non-separating member',sum(not all(s>>5 for s in c) for c in typ))
