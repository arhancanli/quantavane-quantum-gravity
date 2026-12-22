import sys; sys.path.insert(0,'.')
from cegar import *
exec(open('t1.py').read().split("RND=False")[0].split("rng=np.random")[0]); 
src=open('t1.py').read(); i=src.index("names="); j=src.index("RND=False"); exec(src[i:j]); RND=False
rng=np.random.default_rng(0)
W,term=jc(rng,'C'); S,_=S_of(W,term,6); b={k:i+2 for i,k in enumerate('CDEFGO')}
r=lambda q:sum(1<<b[k] for k in q)
L6=[1|r(q) for q in ('CDE','CFG','EGO','DFO')]+[r('CDEFGO')]
print('JC t=6:',decide(S,6,L6,verbose=True)[:3])
W,term=jc(rng,'c'); S,_=S_of(W,term,5); b={k:i+2 for i,k in enumerate('DEFGO')}
L5=[1|r(q) for q in ('DE','FG','EGO','DFO')]+[r('DEFGO')]
print('t=5 star-c:',decide(S,5,L5,verbose=True)[:3])
