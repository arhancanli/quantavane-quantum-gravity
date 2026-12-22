import sys; sys.path[:0]=['.','lane3']
import numpy as np, time, rt
from pats import graph
from k23t import target
from bellx import reweight
D=[(i,j,1) for i in range(2) for j in range(3)]
for a,b,wu,wv in [((3,3),(2,2,2),(1,1),(1,1,1)),((3,3),(2,2,2),(2,2),(1,2,2)),((2,3),(2,2,2),(2,2),(2,2,2)),((3,3),(1,2,2),(2,2),(2,2,2))]:
    n,W,lab=graph(2,3,D,a,b,wu,wv,[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5); S,g,U=target(6,n,W); U=[int(round(2*x)) for x in U]
    # SSA/MMI sanity
    f=lambda m:0 if m in(0,127) else U[127^m if m>>6&1 else m]
    mmi=min(f(x|y)+f(y|z)+f(x|z)-f(x)-f(y)-f(z)-f(x|y|z) for x in range(1,128) for y in range(x+1,128) if not x&y for z in range(y+1,128) if not z&(x|y) and (x|y|z)!=127)
    r=rt.decide(U,6,limit=4000,tlimit=60); print(a,b,wu,wv,'g',g,'min MMI',mmi,{k:r.get(k) for k in('status','obj','types','edges','it','sec')},flush=True)
