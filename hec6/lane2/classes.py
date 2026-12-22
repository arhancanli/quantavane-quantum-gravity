"""Label classes for t other terminals in the 4-cube: distinct labels (equal labels merge -> fewer terminals), up to S4 x swap(A,B)=complement."""
import itertools
perm=list(itertools.permutations(range(4)))
def act(p,x): return sum((x>>i&1)<<p[i] for i in range(4))
def canon(L): return min(tuple(sorted((act(p,x)^f) for x in L)) for p in perm for f in (0,15))
def reg(L): return [tuple(x>>i&1 for x in L) for i in range(4)]
def antichain(L):
    R=reg(L); return all(not all(a<=b for a,b in zip(R[i],R[j])) for i in range(4) for j in range(4) if i!=j)
def classes(t): return sorted({canon(L) for L in itertools.combinations(range(16),t)})
if __name__=='__main__':
    for t in (4,5,6): C=classes(t); print(t,'distinct-label classes',len(C),'with the four regions an antichain',sum(map(antichain,C)))
    C=classes(5); print([''.join('ABCDEFGHIJKLMNOP'[x] for x in L) for L in C if antichain(L)][:200])
