import sys; sys.path.insert(0,'..'); sys.path.insert(0,'.')
import numpy as np, plat; from plat import *
from ratio_ctrl import *
nm=dict(zip('ABCDEFGO',range(8))); n,W=build(7,*G7,nm); MM=lambda s:sum(1<<nm[q] for q in s); comp=lambda s:''.join(q for q in 'ABCDEFGO' if q not in s)
cols=[]
for r in ['ACDE',comp('BCDF'),comp('BCEG'),'ACFG','AB']:
    fl='O' in r; m=MM(comp(r)) if fl else MM(r); l,S=to_cube(7,n,W,[m],None,which=0); cols.append(1-l if fl else l)
lab_=np.array(cols).T@(1<<np.arange(5)); T=[int(x) for x in lab_[:8]]; print('labels',T,'n',n)
class PP: pass
p=PP(); p.M=80; p.E=E; p.m=4; c=cube_weights(p,W,lab_); c/=c.sum(); q=Q(T[2:]); lam,g,z,b,ok=q.extract(c); print('lam',lam,'g',g,'rho',lam/g); h,c2=q.worst(z,b,np.zeros(80)); print('worst h',h,'z',z.round(3),'b',[(int(r),round(x,3)) for r,x in zip(q.regs,b) if x>0])
