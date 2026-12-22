import pickle,glob,numpy as np; from homo import *
real=[3,5,9,6,10,12]; s=Stage(real); nm=['A','B']+[format(l,'04b') for l in real[:-1]]
for f in ['hits6.pkl']+glob.glob('six_*.pkl'):
    d=pickle.load(open(f,'rb'))
    for r in (d if isinstance(d,list) else [dict(c=d[1],T=d[0])]):
        S0=Stage(r['T']) if 'T' in r else s; best=None
        for q in range(12):
            h,z,b=S0.extract(r['c'],0,noise=.0005*q,rng=np.random.default_rng(q)); c=S0.worst(z,b,0); h2=S0.h01(c,z,b)[0]; ns=int(((b>1e-7)&(S0.sep>0)).sum()); nn=int(((b>1e-7)&(S0.sep==0)).sum())
            if h2<-TOL and (best is None or ns<best[0]): best=(ns,nn,(z/z[z>1e-7].min()).round(3).tolist(),round(h2,4))
        print(f,'fewest distinct separated negative regions seen',best)
