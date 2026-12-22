"""Fewest separated negative regions in a failing LOCAL pattern (every boundary label a terminal = strongest version). Control for twoneg.py."""
import re; src=open('minneg.py').read().split("rng=np.random")[0]; exec(src); from sweep import *
LIB=[x for f in sorted(glob.glob('lib_*.pkl')) for x in pickle.load(open(f,'rb'))]; rng=np.random.default_rng(8); t0=time.time(); out=[]; ex=None
while time.time()-t0<float(sys.argv[1]):
    c,W,_=LIB[rng.integers(len(LIB))]; s=Stage(W); S=s.S(c)[0]; D=[c[DIR==i].sum() for i in range(5)]; g=(S[0]+S[1]-D[4])/2
    h,z,b=s.extract(c,0,S=S); T=np.where((b>1e-8)&(s.sep>0),S,-1.)
    if ext(s,c,T,D,g)>-TOL: T=np.where(b>1e-8,S,-1.)
    if ext(s,c,T,D,g)>-TOL: out.append((99,99)); continue
    for r in rng.permutation(np.nonzero(T>0)[0]):
        o=T[r]; T[r]=-1
        if ext(s,c,T,D,g)>-TOL: T[r]=o
    k=(int(((T>0)&(s.sep>0)).sum()),int(((T>0)&(s.sep==0)).sum())); out.append(k)
    if ex is None or k<ex[0]: ex=(k,sorted(W),[format(int(r),'011b') for r in s.r[T>0]],s.keep)
import collections; print('RESULT minimal failures (separated neg, other neg): count',sorted(collections.Counter(out).items())); print(ex)
