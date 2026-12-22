"""print a realising graph found by cg_run: vertex labels on X-cuts (p) and AX-cuts (a), then the edges. usage: show.py target.json t"""
import sys,json,pickle,os; import numpy as np
sys.path.insert(0,'..'); from cand import mincut
T=json.load(open(sys.argv[1])); t=int(sys.argv[2]); d=pickle.load(open(sys.argv[1]+'.pkl','rb')); s=d['sol']; E,w,tid,S,V=s['E'],np.asarray(s['w']),list(s['tid']),list(s['S']),s['T']; N=6
def swap(S,o):
    F=63; R=[0]*64
    for m in range(1,64): R[m]=S[(F&~m)|(1<<o)] if m>>o&1 else S[m]
    return R
o=next(o for o in range(7) if (S==T if o==6 else S==swap(T,o))); term=list(tid)
if o<6: term[o],term[6]=tid[6],tid[o]                    # party i sits at vertex term[i]
for D in range(1,61):
    if np.abs(w*D-np.rint(w*D)).max()<2e-3: break
ed=[(E[i][0],E[i][1],int(round(w[i]*D))) for i in range(len(w)) if round(w[i]*D)]; use=sorted({x for e in ed for x in e[:2]}|set(term)); ix={v:i for i,v in enumerate(term)}
for v in use:
    if v not in ix: ix[v]=len(ix)
ed=[(ix[a],ix[b],c) for a,b,c in ed]; n=len(ix); print('denominator',D,'purifier slot',o,'vertices',n,'edges',len(ed))
while True:                                              # drop vertices of degree 2 (two edges): series rule
    nb={}
    for i,j,c in ed: nb.setdefault(i,[]).append((j,c)); nb.setdefault(j,[]).append((i,c))
    v=next((v for v in nb if v>=t+2 and len(nb[v])<=2),None)
    if v is None: break
    ed=[e for e in ed if v not in e[:2]]
    if len(nb[v])==2:
        (a,c1),(b,c2)=nb[v]; k=min(c1,c2); hit=[q for q,e in enumerate(ed) if set(e[:2])=={a,b}]
        if hit: ed[hit[0]]=(a,b,ed[hit[0]][2]+k)
        else: ed.append((min(a,b),max(a,b),k))
live=sorted({x for e in ed for x in e[:2]}|set(range(t+2))); ren={v:i for i,v in enumerate(live)}; ed=[(ren[a],ren[b],c) for a,b,c in ed]; n=len(live); print('after the series rule: vertices',n,'edges',len(ed))
from collections import deque
def side(src,snk):
    adj=[dict() for _ in range(n+2)]
    for i,j,c in ed: adj[i][j]=adj[i].get(j,0)+c; adj[j][i]=adj[j].get(i,0)+c
    s,tt=n,n+1
    for i in src: adj[s][i]=10**9; adj[i].setdefault(s,0)
    for i in snk: adj[i][tt]=10**9; adj[tt].setdefault(i,0)
    f=0
    while True:
        p={s:None}; q=deque([s])
        while q and tt not in p:
            x=q.popleft()
            for y,c in adj[x].items():
                if c>0 and y not in p: p[y]=x; q.append(y)
        if tt not in p: return f,set(p)
        y=tt; m=10**9
        while p[y] is not None: m=min(m,adj[p[y]][y]); y=p[y]
        y=tt; f+=m
        while p[y] is not None: x=p[y]; adj[x][y]-=m; adj[y][x]=adj[y].get(x,0)+m; y=x
P=[[0]*(1<<t) for _ in range(n)]; A=[[0]*(1<<t) for _ in range(n)]; C=[0]*n
for X in range(1<<t):
    out=[2+j for j in range(t) if not X>>j&1]; on=[2+j for j in range(t) if X>>j&1]
    if X:
        f,s1=side(on,[0,1]+out); m=X<<2; m=m if m<64 else 127^m; assert f==D*T[m]
        for v in range(n): P[v][X]=v in s1
    f,s2=side([0]+on,[1]+out)
    for v in range(n): A[v][X]=v in s2
f,s3=side([0,1],[2+j for j in range(t)])
nm=lambda L:'|'.join(''.join(str(j) for j in range(t) if X>>j&1) for X in range(1<<t) if L[X] and not any(X>>j&1 and L[X^(1<<j)] for j in range(t))) or '0'
name=['A','B']+[str(j) for j in range(t)]+['x%d'%i for i in range(n-t-2)]
for v in range(t+2,n): print(name[v],'K ' if v in s3 else 'out','p=',nm(P[v]),' a=',nm(A[v]).replace('0','0') if not A[v][0] else 'ALL',' deg',sum(c for i,j,c in ed if v in (i,j)))
print(' '.join(f'{name[i]}-{name[j]}:{c}' for i,j,c in sorted(ed)))
