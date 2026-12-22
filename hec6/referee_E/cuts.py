# Referee's own exact cut tables. Vertices: 0=A, 1=B, 2..t+1 = T, then ordinary vertices. Weights are Python ints / int64.
import numpy as np, itertools
_c={}
def table(n):
    if n not in _c:
        s=np.arange(1<<n); bits=((s[:,None]>>np.arange(n))&1).astype(bool)
        pr=[(i,j) for i in range(n) for j in range(i+1,n)]
        X=np.stack([bits[:,i]^bits[:,j] for i,j in pr],1).astype(np.int64)
        _c[n]=(X,{p:k for k,p in enumerate(pr)},pr)
    return _c[n]
def vec(n,w):
    X,ix,pr=table(n); v=np.zeros(len(pr),dtype=np.int64); tot=0
    for (i,j),x in w.items():
        assert isinstance(x,int) and x>=0,(i,j,x)
        if i!=j: v[ix[min(i,j),max(i,j)]]+=x; tot+=x
    if tot>=2**61: raise OverflowError
    return v
def costs(n,w): return table(n)[0]@vec(n,w)
def ent(n,t,co):
    # S[r], r = bit pattern of the terminals (bit0=A, bit1=B, others T)
    return co.reshape(1<<(n-t-2),1<<(t+2)).min(0)
def argcuts(n,t,co,r):
    c=co.reshape(1<<(n-t-2),1<<(t+2))[:,r]; m=c.min(); return [ (int(k)<<(t+2))|r for k in np.nonzero(c==m)[0]]
def smallest(L):
    a=L[0]
    for x in L: a&=x
    assert a in L; return a
def largest(L):
    a=0
    for x in L: a|=x
    assert a in L; return a
