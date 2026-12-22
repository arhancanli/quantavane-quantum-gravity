import sys,time; sys.path.insert(0,'.')
from pm import *
Q=Cube(4); ei={e:i for i,e in enumerate(Q.E)}
L1=[1,2,4,8]; L2=[3,5,6,9,10,12]; L3=[7,11,13,14]
cases={'L2+L3':L2+L3,'L2-3+L3':L2[1:]+L3,'L2+L3-7':L2+L3[1:],'L2-3-12+L3':L2[1:-1]+L3,'L2-3-5+L3':L2[2:]+L3,'L2-3+L3-7':L2[1:]+L3[1:],'L2-3+L3-13':L2[1:]+[7,11,14],'L1+L3':L1+L3,'L1+L3-7':L1+L3[1:],'L1+L2':L1+L2,'L1..3':L1+L2+L3,'L2':L2,'chain-ish 1,3,7,2':[1,3,7,2],'L1-1+L3-7':[2,4,8,11,13,14],'L1-1+L3-14':[2,4,8,7,11,13]}
rng=np.random.default_rng(int(sys.argv[1])); lim=float(sys.argv[2])
uv6={(u,v) for u in L3 for v in L2 if u&v==v}
for name in (sys.argv[3].split(';') if len(sys.argv)>3 else cases):
    W=cases[name]; best=0; cnt=0; t0=time.time(); cur=None
    while time.time()-t0<lim:
        if cur is None or rng.random()<.25:
            c=np.zeros(len(Q.E)); mode=rng.integers(3)
            for k,(x,y) in enumerate(Q.E):
                pr=1 if (x==15 or y==0 or (x,y) in uv6) else .3
                if mode==1: pr=.8
                if rng.random()<pr: c[k]=rng.integers(1,4)
            w=np.zeros(14)
            for x in W: w[x-1]=rng.integers(1,4)
        else:
            c=np.maximum(0,cur[0]+rng.normal(size=len(Q.E))*.3*(rng.random(len(Q.E))<.2)); w=cur[1].copy()
            for x in W: w[x-1]=max(0,w[x-1]+rng.normal()*.3*(rng.random()<.2))
        p=Q.project(c,w,rng)
        if p is None: continue
        c,w=p; d=Q.data(c,w)
        if not d['ok'] or d['g']<=1e-3: continue
        r=Q.solve(c,w)[0]; cnt+=1
        if r>best+1e-4: best=r; cur=(c,w)
    print(f'{name:18s} |W|={len(W)} tested {cnt} best gap/g {best:.4f}',flush=True)
