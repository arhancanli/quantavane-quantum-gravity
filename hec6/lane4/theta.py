"""Structured dual: bipartite graph of reverse pairs x<y (x can only remove, y only add), properly edge-coloured by the N negatives, more edges than vertices.
LP over ALL data (p,z): max sum_e (p_k(x)-p_k(y)) - 1/2 sum_x a'(x) - 1/2 sum_y a(y). Positive = exact violation of (G'). usage m N cpu-seconds seed z1"""
import numpy as np,sys,time; from g3 import *
def randgraph(m,N,rng,shape):
    n=1<<m; full=n-1
    up=lambda x:[y for y in range(1,full) if y!=x and x&y==x]; dn=lambda y:[x for x in range(1,full) if y!=x and x&y==x]
    # vertices as chains between two degree-3 ends; build random theta with path lengths shape, start side random
    for _ in range(200):
        s=rng.integers(2); a=int(rng.integers(1,full)); b=int(rng.integers(1,full)); sb=(s+shape[0])%2
        used={(a,s),(b,sb)}
        if a==b: continue
        E=[];ok=True
        for L in shape:
            cur,cs=a,s; path=[(a,s)]
            for j in range(L-1):
                c=[v for v in (up(cur) if cs==0 else dn(cur)) if (v,1-cs) not in used]
                if j==L-2: c=[v for v in c if (b!=v and ((v&b)==(v if 1-cs==0 else b)))]
                if not c: ok=False;break
                cur=int(rng.choice(c));cs=1-cs;used.add((cur,cs));path.append((cur,cs))
            if not ok: break
            path.append((b,sb))
            if L==1 and not ((a&b)==(a if s==0 else b)): ok=False;break
            E+=[(path[i],path[i+1]) if path[i][1]==0 else (path[i+1],path[i]) for i in range(L)]
        if not ok: continue
        # proper edge colouring, random greedy
        for _ in range(20):
            col={};good=True
            for (u,v) in [E[i] for i in rng.permutation(len(E))]:
                bad={c for (e,c) in col.items() if u in e or v in e}; fr=[k for k in range(N) if k not in bad]
                if not fr: good=False;break
                col[(u,v)]=int(rng.choice(fr))
            if good and len(col)==len(E): return used,col
    return None
def obj(P,used,col):
    m,n,N=P.m,P.n,P.N; g=np.zeros(P.nq); Z=N*n
    for ((x,_),(y,_)),k in col.items(): g[k*n+x]+=1; g[k*n+y]-=1
    for (v,s) in used:
        if s==1:
            g[Z:]-=.5*P.sz[v]; g[[k*n+v for k in range(N)]]+=.5
        else:
            g[Z:]-=.5*(1-P.sz[v]); g[[k*n+n-1 for k in range(N)]]+=.5; g[[k*n+v for k in range(N)]]-=.5
    return g
if __name__=='__main__':
    m,N,sec,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); P=Prob(m,N,np.ones(m) if sys.argv[5]=='1' else None); rng=np.random.default_rng(seed)
    t0=time.process_time(); c={};b=(0,)
    while time.process_time()-t0<sec:
        sh=[(3,3,3),(2,4,4),(2,2,4),(2,2,2),(1,3,3),(3,3,5),(4,4,4)][rng.integers(7)]; r=randgraph(m,N,rng,sh)
        if r is None: continue
        g=obj(P,*r); q=P.best(g); v=g@q; h=c.setdefault(sh,[0,0]); h[0]+=1; h[1]+=v>1e-6
        if v>b[0]+1e-9: b=(v,q,r,sh)
    print('RESULT theta',sys.argv[1:],c,'max',round(b[0],4),flush=True)
    if b[0]>1e-6:
        p,z=show(P,b[1]); print('z',np.round(z,3),b[3]); print({(format(x[0],f'0{m}b'),format(y[0],f'0{m}b')):k for (x,y),k in b[2][1].items()}); print(np.round(p/z.max(),3)); np.save(f'th_{m}_{N}.npy',b[1])
