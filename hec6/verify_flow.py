"""Second, independent check of every graph: integer max-flow for all 63 regions on the integer graph (own Dinic, Python ints)."""
import json,glob
from collections import deque
def maxflow(n,edges,S,T):
    g=[[] for _ in range(n+2)]; s,t=n,n+1
    def add(u,v,a,b): g[u].append([v,a,len(g[v])]); g[v].append([u,b,len(g[u])-1])
    for u,v,w in edges: add(u,v,w,w)
    INF=10**12
    for x in S: add(s,x,INF,0)
    for x in T: add(x,t,INF,0)
    f=0
    while True:
        lv=[-1]*(n+2); lv[s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for v,c,_ in g[u]:
                if c and lv[v]<0: lv[v]=lv[u]+1; q.append(v)
        if lv[t]<0: return f
        it=[0]*(n+2)
        def dfs(u,p):
            if u==t: return p
            while it[u]<len(g[u]):
                e=g[u][it[u]]
                if e[1] and lv[e[0]]==lv[u]+1:
                    d=dfs(e[0],min(p,e[1]))
                    if d: e[1]-=d; g[e[0]][e[2]][1]+=d; return d
                it[u]+=1
            return 0
        while True:
            d=dfs(s,INF)
            if not d: break
            f+=d
import itertools,sys
sys.path.insert(0,'.')
from common import RAYS,IDX
import pickle
for k in (110,145,168,146,180,181):
    g=json.load(open(f'data/graph_{k}.json'))
    if isinstance(g,list): g=dict(vertices=g[0],scale=g[1],edges=g[2],entropy=pickle.load(open(f'data/lp_{k}.pkl','rb'))['R'],ray=k); json.dump(g,open(f'data/graph_{k}.json','w'))
    ok=all(maxflow(g['vertices'],g['edges'],[i for i in range(6) if m>>i&1],[i for i in range(7) if not(i<6 and m>>i&1)])==g['scale']*g['entropy'][IDX[m]] for m in range(1,64))
    from common import orbit
    inorb=tuple(g['entropy']) in set(map(tuple,orbit(RAYS[k]).tolist()))
    print(k,'internal',g['vertices']-7,'edges',len(g['edges']),'scale',g['scale'],'63 max-flows equal the ray:',ok,'| ray is in the published orbit:',inorb)
