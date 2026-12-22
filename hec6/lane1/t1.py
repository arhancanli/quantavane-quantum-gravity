import sys; sys.path.insert(0,'.')
from fm import *; import time, itertools
rng=np.random.default_rng(int(sys.argv[1])); mode=sys.argv[2]; T0=time.time(); lim=float(sys.argv[3])
# Ju-Czech graph with C optionally replaced
names='CDEFGO'; 
def jc(rng,cmode):
    lab=['A','B','D','E','F','G','O']+(['C'] if cmode=='C' else [])
    inn=['u1','u2','u3','u4','v13','v14','v23','v24','v12','w1','w2','c']
    ids={k:i for i,k in enumerate(lab+inn)}; W=np.zeros((len(ids),)*2)
    def e(a,b,w): W[ids[a],ids[b]]+=w; W[ids[b],ids[a]]+=w
    r=lambda:rng.integers(1,4)
    for a,b in [('u1','v13'),('v13','u3'),('u3','v23'),('v23','u2'),('u2','v24'),('v24','u4'),('u4','v14'),('v14','u1'),('u1','v12'),('v12','u2'),('u1','w1'),('u2','w2')]: e(a,b,1 if not RND else r())
    for u,w in (('u1',2),('u2',2),('u3',1),('u4',1)): e(u,'A',w if not RND else r())
    for v,t in (('v13','D'),('v14','E'),('v12','O'),('v23','F'),('v24','G')): e(v,'B',1 if not RND else r()); e(v,t,1 if not RND else r())
    for z,ts in (('w1','DEO'),('w2','FGO')):
        for t in ts: e(z,t,1 if not RND else r())
    if cmode=='C': e('u3','C',1); e('u4','C',1)
    else:
        e('u3','c',1 if not RND else r()); e('u4','c',1 if not RND else r())
        for t in 'DEFG': e('c',t,1 if not RND else r())
    return W,[ids[k] for k in (['A','B']+(list('CDEFGO') if cmode=='C' else list('DEFGO')))]
RND=False
bit6={k:i for i,k in enumerate('CDEFGO')}; ms=lambda st,b:sum(1<<b[k] for k in st if k in b)
X6=[ms(q,bit6) for q in ('CDE','CFG','EGO','DFO')]
if mode=='ctl':
    P=Prob(6,X6); P.prep(rng); W,term=jc(rng,'C'); c=P.relabel(W,term); print('nodes',P.n,'edges',len(P.E)); t=time.time(); r=P.solve(c); print('JC t=6 gap/g',r[0],'g',r[1],round(time.time()-t,2),'s')
b5={k:i for i,k in enumerate('DEFGO')}; X5=[ms(q,b5) for q in ('DE','FG','EGO','DFO')]
P=Prob(5,X5); P.prep(rng); best=0;cnt=0
while time.time()-T0<lim:
    W,term=jc(rng,'c'); c=P.relabel(W,term); RND=True
    if c is None: continue
    r=P.solve(c); cnt+=r[1]>0
    if r[0]>best+1e-4: best=r[0]; print('t=5 gap/g',best,'g',r[1],flush=True); np.save(f'bad5_{sys.argv[1]}.npy',W)
print('RESULT t=5 star-c family tested',cnt,'best',best)
