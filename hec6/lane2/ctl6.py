from sweep import *; import twoneg
LIB=[x for f in sorted(glob.glob('lib_*.pkl')) for x in pickle.load(open(f,'rb'))]; rng=np.random.default_rng(77); t0=time.time(); n=h=0
for (N,use) in ((2,'n'),(3,'p3')):           # the data of section 2C (a)/(b)
    p=twoneg.Pr(4,N); d=np.zeros(p.nd); d[:4]=[1,1,1,6]; b=[7/3+0]*N
    val=lambda k,x:0 if x==0 else (4/3 if x&7==[5,3,6][k] else 1/3)
    for x in range(1,15):
        for k in range(N): d[p.ip(k,x)]=val(k,x)
        if use=='n': d[p.inn(x)]=val(2,x)
    for k in range(N): d[p.ip(k,15)]=4/3
    P=lambda x:np.array([d[p.ip(k,x)] for k in range(N)]+[d[p.inn(x)]]); ok=all(np.abs(P(x|1<<i)-P(x)).sum()<=d[i]+1e-9 for x in range(16) for i in range(4) if not x>>i&1)
    print('data',use,'satisfies (H):',ok,'gap of (C):',round(p.gap(d)[0],6),flush=True)
while time.time()-t0<120:
    a,left,th,info=onestart([3,5,6,9,10,12],LIB,rng)
    if a!='nolocal': n+=1; h+=a=='HIT'
print('RESULT control six K4 labels, same routine as the five-label sweep: starts',n,'hits',h)
