"""walk on PURE failing label sets of the m-cube, from lane 4's 8-terminal failure. usage: seed secs m"""
from fast import *
def proj(P,t,k):      # drop terminal k from the pattern index
    Q=np.zeros((P.shape[0]//2,P.shape[1]))
    for Z in range(P.shape[0]): Q[(Z&((1<<k)-1))|((Z>>(k+1))<<k)]+=P[Z]
    return Q
def lift(P,t,rng):    # new terminal index t (last); region Z of the old set becomes Z or Z+new, by P value (cheaper side) chosen later: split by majority
    return P
def canon(m,labs):
    import itertools; best=None; top=(1<<m)-1
    for pm in itertools.permutations(range(m)):
        q=[sum(1<<pm[i] for i in range(m) if x>>i&1) for x in labs]
        for r in (q,[top^x for x in q]):
            r=tuple(sorted(r)); best=r if best is None or r<best else best
    return best
def attempt(C,z,P,rng,kicks):
    r=np.ones(C.E); U0=None
    for k in range(kicks):
        z1,P1=z,P
        if k: 
            z1=z*rng.choice([1,1,1,.5,1.5],len(z)); f=rng.choice([1,1,1,.5,1.5],(C.NZ,1)); P1=P*f
        # any valid starting cuts: use thresholds: everything but bottom
        U=np.ones((C.NZ,C.n)); U[:,0]=0
        ex=None if k==0 else rng.normal(size=C.E)*0.3*abs(P).max()
        path,b=C.seesaw(z1,P1,U,extra=ex)
        if b and b[0]>1e-6: return b
    return None
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); secs=float(sys.argv[2]); m=4; t0=time.time(); from collections import Counter
    seen=Counter(); tried=Counter(); minimal=Counter(); chains=0; store={}
    labs0=[4,11,5,1,6,2,12,8]
    import k4
