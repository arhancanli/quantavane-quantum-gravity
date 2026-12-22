import sys; sys.path.insert(0,'.')
exec(open('pw.py').read().split("rng=np.random")[0])
import itertools
PATS={'K4 L2+L3':L2+L3,'K4-mid':L2[1:]+L3,'K4-triple':L2+L3[1:],'K4-2mids(opp)':[5,6,9,10]+L3,'K4-2mids(adj)':[6,9,10,12]+L3,'theta333':[1,2,4,8,9,10,12,7],'L1+L3':L1+L3,'L1+L2':L1+L2}
for name,W in PATS.items():
    comp=[(x,y) for x in W for y in W if x!=y and x&y==x]; hi=sorted({y for _,y in comp}); lo=sorted({x for x,_ in comp}); du={u:sum(1 for x,y in comp if y==u) for u in hi}; dv={v:sum(1 for x,y in comp if x==v) for v in lo}
    best=(0,None); cnt=0
    for a3,a2,b3,b2,wu,wv in itertools.product((1,2,3),(0,1,2),(1,2,3),(0,1,2),(1,2),(1,2)):
        c=np.zeros(len(Q.E)); w=np.zeros(14)
        def path(a,b,v):   # spread over all geodesics
            bits=[i for i in range(4) if (a^b)>>i&1]; import math
            ps=list(itertools.permutations(bits))
            for p in ps:
                z=a
                for i in p: y=z^(1<<i); c[ei[(z,y)] if (z,y) in ei else ei[(y,z)]]+=v/len(ps); z=y
        for x,y in comp: path(y,x,1.)
        for u in hi: path(15,u,a3 if du[u]>=3 else a2); w[u-1]=wu
        for v in lo: path(v,0,b3 if dv[v]>=3 else b2); w[v-1]=wv
        d=Q.data(c,w)
        if not d['ok'] or d['g']<=1e-3: continue
        cnt+=1; r=Q.solve(c,w)[0]
        if r>best[0]+1e-6: best=(r,(a3,a2,b3,b2,wu,wv,'g',d['g']))
    print(f"{name:15s} |W|={len(W)} edges={len(comp)} tested {cnt} best {best[0]:.4f} {best[1]}",flush=True)
