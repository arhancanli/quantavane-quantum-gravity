import sys; sys.path.insert(0,'kaggle'); from run import *; import run; import faulthandler; faulthandler.dump_traceback_later(17,exit=True)
run.NW=1; rng=np.random.default_rng(int(sys.argv[1])); t=time.time(); c={}
def log(**d):
    k=(d['src'],d['to'],d['m'],d['hit']); c[k]=c.get(k,0)+1
n=0; nd=0
while time.time()-t<12:
    g=libstart(rng) if rng.random()<.5 else cubestart(rng)
    if g is None: continue
    G,n0,P=g; tt=time.time(); nd+=1
    try: r=decide(G,n0,None,0,P,rng,grow=0)
    except RuntimeError as e: print(e); continue
    if time.time()-tt>1: print('slow',round(time.time()-tt,1),n0,len(P),r[1].its,getattr(r[1],'redo',0),len(r[1].rr),flush=True)
    if r[0]<-TOL: n+=1; emptytest(r[1],r[3],r[4],rng,log,(6,5),'A' if n0==32 else 'x',2)
print('draws',nd,'local failures',n,'(src,to,m,hit): count',dict(sorted(c.items())),f'{time.time()-t:.0f}s')
