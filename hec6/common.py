"""Shared conventions, six parties 0..5 plus purifier 6. Entropy vectors: subsets of {0..5}, cardinality then lex."""
import itertools, json
import numpy as np
N=6
def order(n): return [c for k in range(1,n+1) for c in itertools.combinations(range(n),k)]
SUB=order(N); MASK=[sum(1<<i for i in c) for c in SUB]; IDX={m:i for i,m in enumerate(MASK)}; FULL=(1<<(N+1))-1
def canon(m):                       # purity: S(I)=S(complement in 7 parties)
    return FULL^m if m>>N&1 else m
def perm_index(p):                  # q[i]=index of image of subset i under party permutation p of 7 labels
    return [IDX[canon(sum(1<<p[b] for b in range(N+1) if m>>b&1))] for m in MASK]
PERMS=list(itertools.permutations(range(N+1)))
def orbit(v):
    v=np.asarray(v,dtype=np.int64); P=np.array([perm_index(p) for p in PERMS]); return np.unique(v[P],axis=0)
RAYS={110:"1,1,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,4,4,6,6,6,4,4,6,6,6,5,5,5,5,5,5,5,5,4,4,4,4,4,3,3,2",
145:"2,2,2,3,3,3,4,4,5,5,5,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,7,7,6,6,8,7,7,7,8,8,6,8,8,8,9,9,9,9,8,8,8,8,8,8,7,6,6,8,7,7,6,6,6,5,5,5,3",
146:"2,2,2,3,3,3,4,4,5,5,5,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,7,7,6,6,8,7,7,7,8,8,6,8,8,8,9,9,9,9,8,8,8,8,8,6,7,6,8,8,7,7,6,6,6,5,5,5,3",
168:"2,2,2,3,3,3,4,4,5,5,5,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,7,7,6,6,8,7,7,7,8,8,6,8,8,8,9,9,9,9,8,8,8,8,8,6,7,6,6,8,7,7,6,6,6,5,5,5,3",
180:"2,2,2,3,3,3,4,4,5,5,5,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,7,7,6,6,8,7,7,7,8,8,6,8,8,8,9,9,9,9,8,8,8,6,8,6,7,8,6,8,7,7,6,6,6,5,5,5,3",
181:"2,2,2,3,3,3,4,4,5,5,5,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,7,7,6,6,8,7,7,7,8,8,6,8,8,8,9,9,9,9,6,8,8,8,8,6,7,8,6,8,7,7,6,6,6,5,5,5,3"}
RAYS={k:[int(x) for x in s.split(',')] for k,s in RAYS.items()}
assert all(len(v)==63 for v in RAYS.values())
