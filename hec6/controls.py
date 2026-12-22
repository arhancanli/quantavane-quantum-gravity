import sys; sys.path.insert(0,'.')
from rt import *; from common import RAYS,IDX
def show(n,d): print(n,{k:(round(v,4) if isinstance(v,float) else v) for k,v in d.items() if k in('status','obj','it','types','edges','sec')},flush=True)
ghz=[0]+[int((m&7)!=0) for m in range(1,64)]; show('GHZ4 inside N=6 (monogamy violated): expect not',decide(ghz,6))
show('GHZ7: expect not',decide([0]+[1]*63,6))
for k in (110,168): show(f'ray {k}: expect realisable',decide([0]+[RAYS[k][IDX[m]] for m in range(1,64)],6))
b=[x+y for x,y in zip(bell(6,0,1),[0]+[RAYS[168][IDX[m]] for m in range(1,64)])]; show('ray168 + Bell: expect realisable',decide(b,6))
