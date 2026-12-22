import sys; from run import *; import run
run.NW=1; sd=int(sys.argv[1]); mode=sys.argv[2]; rng=np.random.default_rng(sd); log=Log(0); t=time.process_time(); T=lambda:f'{time.process_time()-t:.1f}s'
if mode=='draw':
    c=[0,0,0]
    while time.process_time()-t<6:
        g=cubestart(rng)
        if g is None: c[2]+=1; continue
        G,n,P=g; r=decide(G,n,None,0,P,rng,grow=0); c[r[0]<-TOL]+=1
    print('B draws: no failure, failure, bad',c,T())
elif mode=='five':
    G,P=[(norm(G),P) for G,P in PUBG][sd]; G,P=mutate(G,6,P,rng,None); print('mutated',T(),flush=True); lg=[]
    try: G5,th,P5=remove(G,6,sd%6,P,rng,rounds=6,kicks=2,tend=time.time()+8,log=lg); print('five theta',th,'P',len(P5),T(),lg)
    except TimeoutError: print('timeout',lg,T())
elif mode=='six':
    G,P=[(norm(G),P) for G,P in PUBG][sd]; q=six_info(G,P,rng,None); print('six',q and (q[1],q[2],q[3],q[4]),T())
