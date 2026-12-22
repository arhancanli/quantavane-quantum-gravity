from genc import *; from t1 import facets
for i,q in enumerate(facets()):
    o=[]
    for v in [None]+list(range(6)):
        p=bellpart(q if v is None else empty(q,6,v),6 if v is None else 5); n=6 if v is None else 5; R=[r for r,c in p.items() if c>0]; F=1<<n
        try: cb=GenCube(n,R,20000); o.append((v,len([r for r in R if r<F]),len([r for r in p if r<F and p[r]<0]),sum(1 for r in p if r>=F and p[r]<0),cb.nv,cb.M))
        except TooBig: o.append((v,len(R),'big'))
    print(i,'(emptied, sep+, sep-, nonsep-, nodes, edges)',o,flush=True)
