"""Independent exact check (integers only, own max-flow, no LP). Certificate = integers m,N,z,p,b,labels,sigma, graph (cube edges, pendant weights).
Shows: e = sum z_i S(AX_i) + sum_tau d_tau S(tau) - sum b_k S(AZ_k) is valid (contraction data p) and e(S_G) < e(b_AB) * g(G)."""
import json,sys
from collections import deque
def maxflow(adj,S,Tn):
    s,t='s','t'; cap={}
    def ad(u,v,c): cap.setdefault(u,{}); cap.setdefault(v,{}); cap[u][v]=cap[u].get(v,0)+c; cap[v].setdefault(u,0)
    for u,v,c in adj: ad(u,v,c); ad(v,u,c)
    for x in S: ad(s,x,10**15)
    for x in Tn: ad(x,t,10**15)
    fl=0
    while 1:
        pr={s:None};Q=deque([s])
        while Q and t not in pr:
            u=Q.popleft()
            for v,c in cap[u].items():
                if c>0 and v not in pr: pr[v]=u;Q.append(v)
        if t not in pr: return fl
        v=t;a=10**18
        while pr[v] is not None: a=min(a,cap[pr[v]][v]);v=pr[v]
        v=t
        while pr[v] is not None: cap[pr[v]][v]-=a;cap[v][pr[v]]+=a;v=pr[v]
        fl+=a
for fn in (sys.argv[1:] if __name__=='__main__' else []):
    d=json.load(open(fn)); m,N,z,p,b=d['m'],d['N'],d['z'],d['p'],d['b']; n=1<<m; J=[j for j,w in enumerate(d['w']) if w]; lab=[d['labels'][j] for j in J]; sig=[d['sigma'][j] for j in J]; w=[d['w'][j] for j in J]; t=len(J)
    ok=all(type(v) is int for r in p for v in r) and all(p[k][0]==0 and p[k][n-1]==b[k] and all(0<=v<=b[k] for v in p[k]) for k in range(N))
    lip=all(sum(abs(p[k][x]-p[k][x|1<<i]) for k in range(N))<=z[i] for x in range(n) for i in range(m) if not x>>i&1)
    X=[frozenset(j for j in range(t) if lab[j]>>i&1) for i in range(m)]; Z=[frozenset(j for j in range(t) if sig[j][k]) for k in range(N)]
    G=[(x,y,c) for x,y,c in d['edges']]+[(lab[j],('T',j),w[j]) for j in range(t)]; A,B=n-1,0; Te=[('T',j) for j in range(t)]; V=set(Te)|{A,B}
    G.append((A,B,0)); S=lambda R:maxflow(G,list(R),list(V-set(R)))
    SAX=[S({A}|{Te[j] for j in x}) for x in X]; SAZ=[S({A}|{Te[j] for j in x}) for x in Z]; dl=[sum(abs(p[k][lab[j]]-sig[j][k]*b[k]) for k in range(N)) for j in range(t)]
    sa,sb,sab=S({A}),S({B}),S({A,B}); beta=sum(z)-sum(b); e=sum(a*s for a,s in zip(z,SAX))+sum(a*S({Te[j]}) for j,a in enumerate(dl))-sum(a*s for a,s in zip(b,SAZ)); g2=sa+sb-sab
    inc=all(not(a<=c) for a in Z for c in Z if a is not c); bad=2*e<beta*g2
    print('RESULT verify',fn,'m',m,'N',N,'t',t,'data ok',ok,'Lipschitz',lip,'negatives antichain',inc,'X distinct',len(set(X))==m,'X meets Z',len(set(X)&set(Z)),'| e(b_AB)=',beta,'2g=',g2,'e(S)=',e,'e - g e(b_AB) =',(2*e-beta*g2)/2,'VIOLATION' if ok and lip and bad and beta>0 else 'no violation')
