"""Machinery check: published facets. worst() on their own regions must give a violation; extract on that graph must fail; time per LP."""
import sys; from pc import *; sys.path.insert(0,HERE+'/../../lcc'); from lcc_test import parse,bell,P as PP
def facets():
    tex=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex').read(); tex=tex[tex.index('label{app:facet-examples}'):]; out=[]
    for q in parse(tex):
        T=[p for p in PP if p not in 'AB']; pos={}; bb=np.zeros(128); y=0
        for J,c in q.items():
            if ('A' in J)!=('B' in J): J=J if 'A' in J else frozenset(PP)-J; r=sum(1<<T.index(p) for p in J if p in T); 
            else: J=J if 'A' not in J else frozenset(PP)-J; r=64+sum(1<<T.index(p) for p in J)
            pos[r]=pos.get(r,0)+c
        out.append(pos)
    return out
if __name__=='__main__':
    rng=np.random.default_rng(0)
    for i,q in enumerate(facets()):
        X=[r for r,c in q.items() if r<64 and c>0]; oth=[(r-64,c) for r,c in q.items() if r>=64 and c>0]; tot=sum(c for r,c in q.items() if r<64); print(i,'m',len(X),'nonsep positives',[(format(a,'06b'),c) for a,c in oth],'bell',tot)
        cb=cube(6,X); print('   nodes',cb.nv,'edges',cb.M,flush=True)
