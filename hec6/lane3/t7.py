import sys; sys.path[:0]=['.','lane3']
import numpy as np, itertools
from pats import graph
from k23t import target
from bellx import reweight, entropies, cutmat
from mv import move, fmt
from scipy.optimize import linprog
D=[(i,j,1) for i in range(2) for j in range(3)]
def bells(U,n=7):
    P=list(itertools.combinations(range(n),2)); A=np.array([[(m>>i&1)!=((m>>j&1) if j<6 else 0) for i,j in P] for m in range(1,64)],float); r=linprog(np.zeros(21),A_eq=A,b_eq=np.array(U[1:],float),bounds=(0,None)); return r.status,(None if r.x is None else {P[k]:round(float(x),4) for k,x in enumerate(r.x) if x>1e-7}),np.linalg.lstsq(A,np.array(U[1:],float),rcond=None)[1]
for a,b,wu,wv in [((2,2),(1,1,1),(1,1),(1,1,1)),((3,3),(2,2,2),(1,1),(1,1,1)),((3,3),(2,2,2),(2,2),(1,2,2)),((2,3),(2,2,2),(2,2),(2,2,2))]:
    n,W,lab=graph(2,3,D,a,b,wu,wv,[{0:1},{1:1}],[{2:1},{3:1},{4:1}],5); S,g,U=target(6,n,W); r=reweight(6,n,W)
    print(a,b,wu,wv,'g',g,'own',r['ok'],r['gap'],r['it'],'Bell-only LP (0=yes,2=no)',bells(U)[:2]); 
    print('   F(X)-g by mask', [U[1|(X<<2)] if X<16 else U[2|((~X&15)<<2)] for X in range(32)])
    d,_,_,info=move(6,n,W,g=g); print('   move',None if d is None else fmt(d,info,lab))
