"""Fresh check of merges15.json and row_graph.json from the files alone (standard library only, own push-relabel max-flow), and Bell values of all five-party facets."""
import json,itertools,os
def mf(n,ed,A,B):                                            # push-relabel with FIFO queue, integers
    from collections import deque
    s,t=n,n+1; N=n+2; c=[dict() for _ in range(N)]
    def ad(u,v,x,y): c[u][v]=c[u].get(v,0)+x; c[v][u]=c[v].get(u,0)+y
    for u,v,w in ed: ad(u,v,w,w)
    for a in A: ad(s,a,10**9,0)
    for b in B: ad(b,t,10**9,0)
    h=[0]*N; ex=[0]*N; h[s]=N; q=deque()
    for v in list(c[s]):
        x=c[s][v]; c[s][v]=0; c[v][s]+=x; ex[v]+=x; ex[s]-=x; q.append(v)
    while q:
        u=q.popleft()
        while ex[u]>0:
            for v in c[u]:
                if c[u][v]>0 and h[u]==h[v]+1:
                    x=min(ex[u],c[u][v]); c[u][v]-=x; c[v][u]+=x; ex[u]-=x; ex[v]+=x
                    if v not in(s,t) and ex[v]==x: q.append(v)
                    if ex[u]==0: break
            else: h[u]=1+min(h[v] for v in c[u] if c[u][v]>0)
    return ex[t]
def ok(T,N,r):
    tm=r['party_vertices']; return all(mf(r['vertices'],r['edges'],[tm[i] for i in range(N) if m>>i&1],[tm[i] for i in range(N+1) if not(i<N and m>>i&1)])==r['denominator']*T[m] for m in range(1,1<<N))
M=json.load(open('merges15.json')); print('merges ok',sum(ok(v['target'],6,v['graph']) for v in M.values()),'of',len(M),'| I(A:B) of targets',{v['target'][1]+v['target'][2]-v['target'][3] for v in M.values()})
R=json.load(open('row_graph.json')); print('row graph ok',ok(R['S'],7,R['graph']),'vertices',R['graph']['vertices'],'edges',len(R['graph']['edges']))
F=json.load(open('../../hec6/data/facets_n5.json')); order=[frozenset(c) for k in range(1,6) for c in itertools.combinations(range(5),k)]; bad=[]
for f in F:
    b={(i,j):sum(x for x,J in zip(f,order) if (i in J)!=(j in J)) for i,j in itertools.combinations(range(6),2)}; nz={k:v for k,v in b.items() if v}
    if nz: bad.append((sum(1 for x in f if x),nz))
print('five-party orbit representatives',len(F),'non-superbalanced:',bad)
