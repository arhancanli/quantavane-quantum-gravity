import cProfile,pstats,sys,resource; from run import *; import run
sd=int(sys.argv[1]); rng=np.random.default_rng(sd); G,P=[(norm(G),P) for G,P in PUBG][sd]
def go():
    info=[]
    try:
        for th in (1.0,0.0):
            t=time.process_time(); r=decide(G,6,sd%6,th,P,rng,grow=3,tend=time.time()+4,info=info); print(th,float(r[0]),r[6],[(a,b,c,float(d)) for a,b,c,d in info],'rows',len(r[1].rr),f'{time.process_time()-t:.1f}s rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,flush=True)
    except TimeoutError: print('timeout',[(a,b,c,float(d)) for a,b,c,d in info],[(len(c.P),c.nv,c.M,len(getattr(c,'rr',[])),getattr(c,'its',0)) for c in CACHE.values()],resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,flush=True)
p=cProfile.Profile(); p.runcall(go); pstats.Stats(p).sort_stats('tottime').print_stats(7)
