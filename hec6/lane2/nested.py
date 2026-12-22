"""Local problem with a nested pair of regions (x1<=x2): 12 labels, ALL ten inner ones terminals. Blind random draws plus plateau-free test h<0.
Control: the same draw routine on the full 4-cube with all 14 inner labels terminals must find failures."""
from homo import *
def draw(rng,V):
    c=np.zeros(M); S=set(V)|{0,15}; ed=[(x,x|1<<i) for x in S for i in range(4) if not x>>i&1 and (x|1<<i) in S]
    if min(S-{0})>0:
        for x,y in ed:
            lvl=pc(y); c[IX[(16|x,16|y)]]=rng.integers(0,4) if x==0 or y==15 else (rng.random()<.8)*rng.integers(1,3)*1.0
    for x in V:
        if rng.random()<rng.choice([.5,.8,1]): c[IX[(x,16|x)]]=rng.integers(1,3)
    return c/max(c.sum(),1)
def tight(c,n):   # contract to own min cuts of the four half-cubes: keep only draws where the half-cubes are min cuts for the terminals they hold
    return c
def run_(V,rng,sec):
    s=Stage(list(V)); t0=time.time(); n=f=0; low=0
    while time.time()-t0<sec:
        c=draw(rng,V); h,_,_=s.extract(c,0); n+=1; f+=h<-TOL; low=min(low,h)
    return n,f,round(low,4)
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); sec=float(sys.argv[2]); full=L2+L3; nest=[x for x in range(1,15) if not (x&1 and not x&2)]
    print('control, 4-cube W=L2+L3 (draws, failures, lowest h)',run_(full,rng,sec),flush=True); print('nested pair, all',len(nest),'inner labels',run_(nest,rng,sec*2),flush=True)
