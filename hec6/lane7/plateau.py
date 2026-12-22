"""PURE case, blind plateau walk: from (c,w) with violation 0 take the dual at extraction g(1+eps) with noise, then a random optimal graph of that dual, and so on. usage: labs seed secs m"""
from fast import *
from collections import Counter
def walk1(C,rng,steps,left):
    q,U=start(C,rng); 
    if q is None: return 0,None
    z,P=q[1],q[2]; n=0
    for k in range(steps):
        if not left(): break
        ex=rng.normal(size=C.E)*rng.choice([.01,.05,.2])*max(z.max(),1e-3); r=C.LP2(z,P,U,ex)
        if r is None: break
        _,c,w=r; F,U,g,q=C.test(c,w); n+=1
        if q is None: break
        if q[0]>1e-6: return n,(q[0],c,w,g,q[1],q[2])
        eps=rng.choice([.02,.1,.3]); F2=F-g*0+0; G=g+eps*max(g,.02); noise=np.r_[rng.random(C.NZ)*eps*.05]
        q=C.LP1(F2+noise,G,w,C.D@c,U)
        if q is None or q[0]<1e-9: break
        z,P=q[1],q[2]
    return n,None
def run(C,seed,secs,steps=25):
    rng=np.random.default_rng(seed); t0=time.time(); left=lambda: time.time()-t0<secs; st=hit=n=0; best=None
    while left():
        st+=1; k,b=walk1(C,rng,steps,left); n+=k
        if b: hit+=1; best=b if best is None or b[0]>best[0] else best
    return st,n,hit,best
if __name__=='__main__':
    m=int(sys.argv[4])
    for spec in sys.argv[1].split('/'):
        labs=[int(x) for x in spec.split(',')]; C=Cube(m,labs); st,n,hit,b=run(C,int(sys.argv[2]),float(sys.argv[3]))
        print('labels',len(labs),spec,'walks',st,'graphs',n,'hits',hit,'best',None if b is None else (round(b[0],4),'g',round(b[3],4)),flush=True)
        if b: pickle.dump((m,labs)+b,open(f'pl_{m}_{len(labs)}_{sys.argv[2]}.pkl','wb'))
