"""Candidate graph from self-dual labels: outer stars with small weights. terminals: 0=A 1=B 2..t+1 others; then inner u, v, then hubs."""
import itertools,sys,json
def parse(txt,t):
    L=[]
    for w in txt.split():
        mn=[sum(1<<int(c) for c in q) for q in w.split(':')[1].split('|')]; L.append([int(any(m&~X==0 for m in mn)) for X in range(1<<t)])
    return L
def weights(f,t):
    for tot in range(1,14,2):
        for w in itertools.product(range(tot+1),repeat=t):
            if sum(w)==tot and all((2*sum(w[j] for j in range(t) if X>>j&1)>tot)==bool(f[X]) for X in range(1<<t)): return w
def graph(sh,nu,nv,t,labels):
    e=list(map(int,open(f'shape{sh}.txt').read().split())); E=[(e[i],nu+e[i+1]) for i in range(0,len(e),2)]; n=nu+nv; b=t+2; L=parse(labels,t); ed=[(b+x,b+y,1) for x,y in E]; deg=[sum(x in q for q in E) for x in range(n)]; N=b+n; W=[]
    for x in range(n):
        if deg[x]>1: ed.append((0 if x<nu else 1,b+x,deg[x]-1))
        w=weights(L[x],t); W.append(w); assert w is not None
        if sum(w)==1: ed.append((2+w.index(1),b+x,1))
        else: ed.append((N,b+x,1)); ed+=[(2+j,N,c) for j,c in enumerate(w) if c]; N+=1
    return N,ed,W
def mincut(N,ed,src,snk):                            # integer augmenting paths
    from collections import deque
    adj=[dict() for _ in range(N+2)]
    for i,j,w in ed: adj[i][j]=adj[i].get(j,0)+w; adj[j][i]=adj[j].get(i,0)+w
    s,t=N,N+1; B=10**9
    for i in src: adj[s][i]=B; adj[i].setdefault(s,0)
    for i in snk: adj[i][t]=B; adj[t].setdefault(i,0)
    fl=0
    while True:
        p={s:None}; q=deque([s])
        while q and t not in p:
            x=q.popleft()
            for y,c in adj[x].items():
                if c>0 and y not in p: p[y]=x; q.append(y)
        if t not in p: return fl
        y=t; m=B
        while p[y] is not None: m=min(m,adj[p[y]][y]); y=p[y]
        y=t
        while p[y] is not None: x=p[y]; adj[x][y]-=m; adj[y][x]=adj[y].get(x,0)+m; y=x
        fl+=m
def vector(N,ed,t):                                   # S over masks of terminals 0..t+1, regions not containing B
    full=(1<<(t+2))-1; return {r:mincut(N,ed,[i for i in range(t+2) if r>>i&1],[i for i in range(t+2) if not r>>i&1]) for r in range(1,full+1) if not r>>1&1}
if __name__=='__main__':
    sh,nu,nv,t=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); N,ed,W=graph(sh,nu,nv,t,sys.argv[5]); S=vector(N,ed,t); full=(1<<(t+2))-1
    print('vertices',N,'edges',len(ed),'star weights',W); print('S_A',S[1],'S_B',S[full&~2],'S_AB',S[full&~3],'2g',S[1]+S[full&~2]-S[full&~3])
    core=[X for X in range(1<<t) if ''.join(str(j) for j in range(t) if X>>j&1) in sys.argv[6].split(',')]; Ls=[1|X<<2 for X in core]
    from cegar import decide,types
    ty=types(sorted(set(Ls)|{1<<k for k in range(2,t+2)}),t,3000); print('labels on the core regions',None if ty is None else len(ty),flush=True)
    r=decide(S,t,Ls,verbose=True,tlimit=240); print('DECIDE',r[0],r[1],'regions',len(r[2]))
