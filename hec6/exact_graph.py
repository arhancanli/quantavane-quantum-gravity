"""Turn each LP solution into an integer graph and check all 63 min cuts exactly by a separate method (all cuts, integers)."""
import sys,pickle,json; sys.path.insert(0,'.')
from fractions import Fraction
from common import *
def brute_mincuts(nv,edges):           # vertices 0..6 terminals, 7.. internal; enumerate every internal assignment
    k=nv-7; assert k<=22; best=np.full(64,np.iinfo(np.int64).max); a=np.arange(1<<k,dtype=np.int64)
    ib=[(a>>i&1).astype(np.int8) for i in range(k)]
    out={}
    for m in range(1,64):
        c=np.zeros(1<<k,dtype=np.int64)
        for u,v,w in edges:
            su=(m>>u&1 if u<6 else 0) if u<7 else ib[u-7]; sv=(m>>v&1 if v<6 else 0) if v<7 else ib[v-7]
            c+=w*(su!=sv)
        out[m]=int(c.min())
    return out
if __name__=='__main__':
    for k in (110,145,168,146,180,181):
        d=pickle.load(open(f'data/lp_{k}.pkl','rb')); w=d['w']; ok=False
        for D in range(1,241):
            z=w*D
            if np.abs(z-np.rint(z)).max()<1e-4*max(1,D/10): ok=True; break
        if not ok: print(k,'no small common denominator; support',int((w>1e-7).sum())); continue
        z=np.rint(w*D).astype(int); used=[(d['E'][e],int(z[e])) for e in np.nonzero(z)[0]]
        ids={v:i for i,v in enumerate(d['tid'])}
        for (u,v),_ in used:
            for q in (u,v): ids.setdefault(q,len(ids))
        edges=[(ids[u],ids[v],c) for (u,v),c in used]; nv=len(ids)
        if nv-7>20: print(k,'denominator',D,'internal vertices',nv-7,'(too many for the all-cuts check)'); json.dump([nv,D,edges],open(f'data/graph_{k}.json','w')); continue
        mc=brute_mincuts(nv,edges); good=all(mc[m]==D*d['R'][IDX[m]] for m in range(1,64))
        print(k,'scale',D,'internal vertices',nv-7,'edges',len(edges),'all 63 min cuts exact:',good)
        json.dump(dict(ray=k,scale=D,vertices=nv,edges=edges,entropy=d['R']),open(f'data/graph_{k}.json','w'))
