"""Targeted: start from failing K4 six-terminal graphs (found blind), remove one terminal by the homotopy with many kicks; report the largest theta reached.
Control on the same code: K4 + one extra random terminal, remove a random one of the seven (success = theta 1)."""
import pickle,glob,collections; from homo import *
from sweep import sym,perm
seed=int(sys.argv[1]); tot=float(sys.argv[2]); rng=np.random.default_rng(seed); t0=time.time(); pool=[(r['c'],[3,5,6,9,10,12]) for f in glob.glob('hits6*.pkl') for r in pickle.load(open(f,'rb'))]+[(c,T) for f in glob.glob('six_*.pkl') for T,c in [pickle.load(open(f,'rb'))]]
pool=[(c,T) for c,T in pool if sorted(T)==[3,5,6,9,10,12]]; th5=[]; ctl=[]; print('START pool',len(pool),flush=True)
while time.time()-t0<tot:
    c,T=pool[rng.integers(len(pool))]; c,T=sym(c,T,perm[rng.integers(24)],15*int(rng.integers(2))); c=c*(1+rng.choice([0,.05,.2])*rng.random(M)); c/=c.sum()
    if Stage(T).extract(c,0)[0]>-TOL: continue
    # diversify: walk on the failing cone of a random valid inequality
    s=Stage(T); h,z,b=s.extract(c,0,noise=.02,rng=rng) if rng.random()<.7 else s.extract(c,0); d=s.worst(z,b,0,reward=rng.choice([.002,.01])*rng.random(M)*(rng.random(M)<.5))
    if s.extract(d,0)[0]<-TOL: c=d
    v=int(rng.choice(T)); c5,th=remove([x for x in T if x!=v],v,c,rng,rounds=40,kicks=6); th5.append(round(float(th),3))
    if c5 is not None: print('FIVE',v,th,flush=True); pickle.dump((T,v,c5),open(f'five_last_{seed}.pkl','wb'))
    if len(th5)%4==0:
        e=int(rng.choice([x for x in range(16) if x not in T])); v=e if rng.random()<.5 else int(rng.choice(T)); T7=T+[e]; c6,th=remove([x for x in T7 if x!=v],v,c,rng,rounds=40,kicks=6); ctl.append(('extra' if v==e else 'pair',round(float(th),3)))
    if len(th5)%8==0: print(f'{time.time()-t0:.0f}s five: n',len(th5),'theta',collections.Counter(th5).most_common(8),'max',max(th5),'control',collections.Counter(ctl).most_common(5),flush=True)
print('RESULT five n',len(th5),'theta',collections.Counter(th5).most_common(12),'max',max(th5),'control',collections.Counter(ctl).most_common(6))
