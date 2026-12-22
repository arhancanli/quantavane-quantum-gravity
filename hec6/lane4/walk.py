"""plateau walk on v=0: new random theta each step + small random objective; accept if v not lower. usage m N seconds seed [z1] [eps]"""
import numpy as np,sys,time; from g3 import *
def walk(P,rng,steps=40,eps=.02):
    P.settheta(rng.exponential(size=P.nr-P.r0)+.05); q=P.best(rng.normal(size=P.nq)); v,y,_=P.val(q); flat=0
    for t in range(steps):
        g=P.B1.T@y; g=g/(np.abs(g).max()+1e-12)+eps*rng.normal(size=P.nq); q2=P.best(g); v2,y2,_=P.val(q2)
        if v2>1e-6 and v2>v+1e-7: q,y,v=q2,y2,v2; continue
        if v>1e-6: return v,q,t
        if v2>=v-1e-9: q,y,v=q2,y2,v2
        P.settheta(rng.exponential(size=P.nr-P.r0)+.05); v,y,_=P.val(q)
    return v,q,steps
if __name__=='__main__':
    m,N,sec,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); zf=np.ones(m) if sys.argv[5]=='1' else None; eps=float(sys.argv[6])
    P=Prob(m,N,zf); rng=np.random.default_rng(seed); t0=time.process_time(); H=[];b=None
    while time.process_time()-t0<sec:
        v,q,t=walk(P,rng,eps=eps); H.append(v)
        if v>1e-6 and (b is None or v>b[0]): b=(v,q)
    H=np.array(H); print(f'RESULT walk m={m} N={N} z1={zf is not None} eps={eps} walks={len(H)} hits={(H>1e-6).sum()} max={H.max():.4g}',flush=True)
    if b is not None:
        np.save(f'hit_{m}_{N}.npy',b[1]); p,z=show(P,b[1]); print('z',np.round(z,3)); print(np.round(p/z.max(),3)[:, 1:])
