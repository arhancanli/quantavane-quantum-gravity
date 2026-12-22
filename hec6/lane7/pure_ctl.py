import sys,pickle; from pure import *
rng=np.random.default_rng(int(sys.argv[2])); secs=float(sys.argv[3]); m=int(sys.argv[4]) if len(sys.argv)>4 else 4
labs=[int(x) for x in sys.argv[1].split(',')]; C=Cube(m,labs); t0=time.time(); st=hit=used=0; best=(0,)
while time.time()-t0<secs:
    st+=1; c=rng.integers(0,3,C.E)*(rng.random(C.E)<.6)*1.; w=rng.integers(1,3,C.t)*1.; F=C.cutF(c,w)
    q=C.LP1(F,rng.uniform(0.3,1)*F.min()/2+0.2,w,C.dirM@c)
    if q is None or q[0]<1e-6: continue
    used+=1; path,b=seesaw(C,q[1],q[2])
    if b and b[0]>1e-6:
        hit+=1
        if b[0]>best[0]+1e-7: best=b; print(st,path,flush=True)
print('labs',labs,'starts',st,'used',used,'hits',hit,'best',round(best[0],5),'secs',round(time.time()-t0,1))
if len(best)>1: pickle.dump((m,labs)+best,open('pc_%s.pkl'%sys.argv[1].replace(',','_'),'wb'))
