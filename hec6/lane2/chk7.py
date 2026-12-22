"""Re-check the third 7-label class directly: many starts of the homotopy with these seven real labels, old detector on the hits."""
import sys; sys.path.insert(0,'..'); from sweep import *; from seesaw import Prob; import ratio
rng=np.random.default_rng(5); LIB=[x for f in sorted(glob.glob('lib_*.pkl')) for x in pickle.load(open(f,'rb'))]
for L in ([1,2,3,5,6,9,12],[1,2,4,7,9,10,12]):
    t0=time.time(); n=h=0; rho=[]
    while time.time()-t0<65:
        a,left,th,info=onestart(L,LIB,rng)
        if a=='nolocal': continue
        n+=1
        if a=='HIT':
            h+=1
            if len(rho)<2: x=ratio.extract(Prob(info[0]),info[2]*20); rho.append(round(float(x[0]),4))
    print('RESULT',L,'starts',n,'hits',h,'old detector rho',rho,flush=True)
