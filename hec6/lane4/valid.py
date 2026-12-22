"""e of a certificate on random graphs (exact integers): must be >= 0. Also e on Bell pairs. Second look at the contraction argument."""
import json,sys,random; from verify4 import maxflow
random.seed(1)
for fn in ['cert_4_333_0.json','cert_3_355_0.json']:
    d=json.load(open(fn)); m,N,z,b,p=d['m'],d['N'],d['z'],d['b'],d['p']; J=[j for j,w in enumerate(d['w']) if w]; lab=[d['labels'][j] for j in J]; sig=[d['sigma'][j] for j in J]; t=len(J)
    dl=[sum(abs(p[k][lab[j]]-sig[j][k]*b[k]) for k in range(N)) for j in range(t)]; X=[[j for j in range(t) if lab[j]>>i&1] for i in range(m)]; Z=[[j for j in range(t) if sig[j][k]] for k in range(N)]
    mn=10**9;zero=0
    def e(G):
        S=lambda R:maxflow(G,R,[v for v in ['A','B']+list(range(t)) if v not in R]); return sum(a*S(['A']+x) for a,x in zip(z,X))+sum(a*S([j]) for j,a in enumerate(dl) if a)-sum(a*S(['A']+x) for a,x in zip(b,Z))
    for r in range(150):
        V=['A','B']+list(range(t)); I=[('v',i) for i in range(random.randint(0,4))]; W=V+I; G=[(u,v,random.randint(1,4)) for a,u in enumerate(W) for v in W[a+1:] if random.random()<random.choice([.15,.3])]+[(u,v,0) for u,v in zip(V,V[1:])]
        v=e(G); mn=min(mn,v); zero+=v==0
    print('RESULT valid',fn,'150 random graphs, min e =',mn,'zeros',zero,'| e(Bell AB)=',e([('A','B',1)]+[(j,j+1,0) for j in range(t-1)]+[('A',0,0)]),'coefficients of S(tau):',dl)
    f=lambda l:format(l,f'0{m}b'); print(' X_i=',X,'\n z=',z,'\n Z_k=',Z,'\n b=',b,'\n graph:',' '.join(f'{f(x)}-{f(y)}:{c}' for x,y,c in d['edges']),'\n terminals (label:weight):',' '.join(f'{j}={f(l)}:{d["w"][J[j]]}' for j,l in enumerate(lab)))
    if m==4: print(' p=',p)
