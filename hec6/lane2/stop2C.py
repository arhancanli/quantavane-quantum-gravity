"""Section 2C, 'where it stops': labels with bit 3 = 0 carry the K4-star numbers, labels with bit 3 = 1 sit at the end point."""
import numpy as np, twoneg
for N in (2,3):
    p=twoneg.Pr(4,N); d=np.zeros(p.nd); d[:4]=[1,1,1,8]; end=[4/3]*N+([0] if N==2 else [])
    def P(x): return end if x>=8 else [0,0,0] if x==0 else [4/3 if x==[5,3,6][k] else 1/3 for k in range(3)]
    for x in range(16):
        v=P(x)
        for k in range(N): d[p.ip(k,x)]=v[k]
        if N==2: d[p.inn(x)]=v[2]
    ok=all(np.abs(np.array(P(x|1<<i))-np.array(P(x))).sum()<=d[i]+1e-9 for x in range(16) for i in range(4) if not x>>i&1); g=p.gap(d)[0]; x=np.array(p.hC.getSolution().col_value)
    print('negatives',N,'n used' if N==2 else 'n = 0','(H)',ok,'gap of (C)',round(g,8),'psi at 123',[round(x[k*16+7],3) for k in range(N)])
