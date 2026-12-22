"""EXACT: the split F-g = S1(T\\X)+S2(X), S1,S2 in HEC_5, is impossible for one 4-terminal graph. e.F<0 while e is an integer nonnegative combination of HEC_5 facets on both sides."""
import numpy as np, itertools
from fractions import Fraction as Q
from scipy.optimize import linprog
from hec5 import facets
A=np.array(list(facets()),int); nm='AB12345xz'; W={'Ax':1,'Az':1,'Bz':2,'1z':1,'2x':1,'3x':1,'4z':1,'xz':1}
bits=lambda s:sum(1<<(int(c)-1) for c in s)
def cut(S): return sum(v for k,v in W.items() if (k[0] in S)!=(k[1] in S))
F=[min(cut({'A'}|{str(i+1) for i in range(5) if X>>i&1}|set(u)) for u in ('','x','z','xz')) for X in range(32)]
SAB=min(cut({'A','B'}|set(u)) for u in ('','x','z','xz')); w=[1,1,1,1,0]
e=[0]*32
for s,v in (('',-1),('23',1),('4',1),('24',-1),('15',1),('135',-1),('145',-1),('1245',1),('1345',1),('12345',-1)): e[bits(s)]=v
print('F(0),F(T),S(AB),w(T):',F[0],F[31],SAB,sum(w),' g=',Q(F[0]+F[31]-SAB,2),' e.F=',sum(a*b for a,b in zip(e,F)),' sum e=',sum(e))
for side in 'AB':
    v=np.array([e[31^X] if side=='A' else e[X] for X in range(32)]); 
    # F(X)=S1(T\X): coefficient of S1(Y) is e(T\Y). S(empty)=0 so entry 0 is dropped
    r=linprog(np.ones(len(A)),A_eq=A[:,1:].T,b_eq=v[1:],method='highs'); 
    for den in range(1,61):
        k=np.rint(r.x*den).astype(int)
        if (k>=0).all() and (k@A[:,1:]==den*v[1:]).all(): print('side',side,'exact combination, denominator',den,'facets used',(k>0).sum()); break
    else: print('side',side,'no exact combination',r.status)
