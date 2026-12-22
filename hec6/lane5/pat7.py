from t1 import *
from hunt import K4
for i,q in enumerate(facets()):
    X={r:c for r,c in q.items() if r<64 and c>0}; h=[p for p in K4 if all(x in X for x in p)]; c=[(F:=63)^x for x in X]
    print(i,'K4 patterns inside',[([format(x,'06b') for x in p],[int(X[x]) for x in p]) for p in h],'other positive coefficients',sorted(int(v) for r,v in X.items() if not h or r not in h[0]))
