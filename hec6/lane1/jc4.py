import numpy as np, sys, itertools
from pm import *
Q=Cube(4); ei={e:i for i,e in enumerate(Q.E)}
def mk(au,uv,vb,wv):
    c=np.zeros(len(Q.E)); w=np.zeros(Q.k)
    for u,a in au.items(): c[ei[(15,u)]]+=a
    for (u,v),a in uv.items(): c[ei[(u,v)]]+=a
    for v,a in vb.items():
        for i in range(4):
            if v>>i&1: c[ei[(v,1<<i)]]+=a/2; c[ei[(1<<i,0)]]+=a/2
    for x,a in wv.items(): w[x-1]=a
    return c,w
mids=[9,5,10,6,12]
uv={(13,9):1,(13,5):1,(13,12):1,(14,12):1,(14,10):1,(14,6):1,(11,9):1,(11,10):1,(7,5):1,(7,6):1}
base=mk({13:2,14:2,11:1,7:1},uv,{v:1 for v in mids},{**{v:1 for v in mids},13:1,14:1,11:1,7:1})
d=Q.data(*base); print('ok',d['ok'],'g',d['g'],'S',d['f'][0],d['f'][-1]); r=Q.solve(*base); print('JC gap/g',r[0])
uv6={(u,v):1 for u in (7,11,13,14) for v in (3,5,6,9,10,12) if u&v==v}
for a in (1,2,3):
  for b in (1,2):
    for wu in (0,1,2):
      for wv in (0,1,2):
        c,w=mk({u:a for u in (7,11,13,14)},uv6,{v:b for v in (3,5,6,9,10,12)},{**{v:wv for v in (3,5,6,9,10,12)},**{u:wu for u in (7,11,13,14)}})
        d=Q.data(c,w)
        if d['ok'] and d['g']>0: print('sym',a,b,wu,wv,'g',d['g'],'gap/g',round(Q.solve(c,w)[0],4))
