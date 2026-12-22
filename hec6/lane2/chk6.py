import sys; sys.path.insert(0,'..'); from homo import *; from seesaw import Prob; import ratio, pickle
real=[3,5,9,6,10,12]; rng=np.random.default_rng(1); hits=[]
import itertools
rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); k=0
while len(hits)<4 and time.time()-t0<170:
    r=run(real,rng); k+=1
    if r['st']=='HIT':
        c=r['c']; s=Stage(real); S=s.S(c)[0]; D=[c[DIR==i].sum() for i in range(5)]; tight=[]
        p=Prob(real); x=ratio.extract(p,c*20); hits.append(r)
        g=(S[0]+S[1]-S[2])/2
        print('HIT',k,'h',round(r['h'],5),'g',round(float(g),5),'D_K-S(AB)',round(float(D[4]-S[2]),6),'old detector rho',x and round(float(x[0]),4),'|b|',(r['b']>0).sum(),'z',r['z'].round(3))
        print('   K edges',{(format(E[e][1]&15,'04b'),format(E[e][0]&15,'04b')):round(float(c[e]/g),3) for e in np.nonzero(c>1e-6)[0] if E[e][0]>=16})
        print('   boundary',{format(E[e][0]&15,'04b'):round(float(c[e]/g),3) for e in np.nonzero(c>1e-6)[0] if E[e][2]==4},'outside',{(format(E[e][1]&15,'04b'),format(E[e][0]&15,'04b')):round(float(c[e]/g),3) for e in np.nonzero(c>1e-6)[0] if E[e][1]<16},flush=True)
pickle.dump(hits,open('hits6.pkl','wb'))
