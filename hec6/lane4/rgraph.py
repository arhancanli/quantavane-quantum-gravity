"""type LP on random coloured bipartite reverse-pair graphs with more edges than vertices, weights lambda in {1,2}; vertex budget = max over colours of the colour sum.
usage rgraph.py N cpu seed nmax"""
import numpy as np,sys,time,pickle; from types_ import *
def solvew(B,side,E,col,lam,N):
    h,T,mem,pi,nv,nz,n=B; g=np.zeros(nv); load=np.zeros((n,N))
    for (x,y),k,l in zip(E,col,lam): g[pi(k,x)]+=l; g[pi(k,y)]-=l; load[x,k]+=l; load[y,k]+=l
    w=load.max(1)/2
    for v,s in enumerate(side):
        if s==1: g[:nz]-=w[v]*mem[v]; g[[pi(k,v) for k in range(N)]]+=w[v]
        else: g[:nz]-=w[v]*(1-mem[v]); g[[pi(k,n+1) for k in range(N)]]+=w[v]; g[[pi(k,v) for k in range(N)]]-=w[v]
    h.changeColsCost(nv,np.arange(nv,dtype=np.int32),-g); h.run(); x=np.array(h.getSolution().col_value); return g@x,x
def rg(rng,N,nmax):
    while 1:
        a=int(rng.integers(3,nmax//2+1)); b=int(rng.integers(3,nmax//2+1)); side=[0]*a+[1]*b; E=[];col=[]
        c={v:set() for v in range(a+b)}
        prs=[(x,y,k) for x in range(a) for y in range(a,a+b) for k in range(N)]; seen=set(); proper=rng.random()<.7; dens=rng.integers(a+b+1,2*(a+b)+3)
        for j in rng.permutation(len(prs)):
            x,y,k=prs[j]
            if (x,y) in seen: continue
            if proper and (k in c[x] or k in c[y]): continue
            seen.add((x,y));c[x].add(k);c[y].add(k);E.append((x,y));col.append(k)
            if len(E)>=dens: break
        if len(E)>a+b: return side,E,col
if __name__=='__main__':
    N,cap,seed,nmax=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); rng=np.random.default_rng(seed); t0=time.process_time(); n=0; hit=[]
    while time.process_time()-t0<cap:
        side,E,col=rg(rng,N,nmax); B=build(side,E,N); n+=1
        for _ in range(3):
            lam=rng.choice([1,1,1,2],len(E)) if _ else np.ones(len(E)); v,x=solvew(B,side,E,col,lam,N)
            if v>1e-7: hit.append((v,side,E,col,lam)); break
    print('RESULT rgraph',sys.argv[1:],'graphs',n,'positive',len(hit),'max',max([h[0] for h in hit],default=0),flush=True)
    if hit: pickle.dump(hit,open(f'rg_{N}.pkl','wb')); h=max(hit,key=lambda h:h[0]); print(h)
