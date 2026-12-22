import json, time, sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
F=np.array(json.load(open('data/facets_n6.json')),dtype=np.int64); print('facets',F.shape,'max|coef|',abs(F).max(),flush=True)
FF=F.astype(np.float64)             # integers < 2^53: float64 products are exact here
ghz=[1]*63                          # control: 7-party GHZ violates monogamy, so must be cut off
for name,v in list(RAYS.items())+[('GHZ control',ghz)]:
    O=orbit(v); D=FF@O.T.astype(np.float64)
    mn=D.min(axis=1); bad=np.nonzero(mn<0)[0]
    print(name,'orbit',len(O),'min value',int(mn.min()),'violated facet classes',len(bad),'tight images',int((D==0).sum()),'first',bad[:8].tolist(),flush=True)
    if len(bad) and name in RAYS:
        i=bad[np.argmin(mn[bad])]; j=int(D[i].argmin()); print('   worst facet',i,F[i].tolist()); print('   ray image',O[j].tolist())
