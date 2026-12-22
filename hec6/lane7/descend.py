"""PURE case, blind starts: random graph with many terminal labels, seesaw to a failure, then drop terminals one at a time. usage: seed secs m kicks ntop"""
from walk import *
from collections import Counter
seed,secs,m,kicks,ntop=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
rng=np.random.default_rng(seed); t0=time.time(); down=Counter(); mini=Counter(); st=hit=0; left=lambda: time.time()-t0<secs
while left():
    st+=1; labs=[int(x) for x in rng.permutation(np.arange(1,(1<<m)-1))[:ntop]]; C=Cube(m,labs)
    q,U=start(C,rng)
    if q is None or q[0]<1e-6: continue
    path,b=C.seesaw(q[1],q[2],U)
    if not b or b[0]<=1e-6: continue
    hit+=1; z,P=b[4],b[5]
    while left():
        ok=False
        for k in rng.permutation(len(labs)):
            nl=labs[:k]+labs[k+1:]; b=attempt(Cube(m,nl),z,proj(P,len(labs),k),rng,kicks); down[len(nl),bool(b)]+=1
            if b: labs=nl; z,P=b[4],b[5]; pickle.dump((m,labs)+b,open(f'desc_{m}_{len(labs)}_{seed}.pkl','wb')); break
            if not left(): break
        else: break
        if not b: break
    mini[len(labs),canon(m,labs) if m<6 else tuple(labs)]+=1
print('RESULT seed',seed,'m',m,'top',ntop,'blind starts',st,'failures found',hit,'secs',round(time.time()-t0)); print('drops (size,success):',dict(sorted(down.items())))
for k,v in sorted(mini.items())[:14]: print(k[0],[format(x,f'0{m}b') for x in k[1]],v)
