import sys; sys.path.insert(0,'.')
exec(open('hunt.py').read().split("if __name__=='__main__':")[0])
import json
def theta(a,b,c):   # node lists alternate; endpoints 0 and 1; returns edges,n
    E=[];n=2
    for L in (a,b,c):
        prev=0
        for k in range(L-1): E.append((prev,n)); prev=n; n+=1
        E.append((prev,1))
    return E,n
def subdK4(): 
    E=[];n=4
    for i in range(4):
        for j in range(i): E+= [(i,n),(j,n)]; n+=1
    return E,n
def dumb():  # two hexagons sharing one node
    E=[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(6,7),(7,8),(8,9),(9,10),(10,0)]; return E,11
HS={'th333':theta(3,3,3),'th244':theta(2,4,4),'K4':subdK4(),'dumb':dumb(),'th224':None,'th335':theta(3,3,5)}
HS={k:v for k,v in HS.items() if v}
def colour(E,n):
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    col=[-1]*n; col[0]=0; st=[0]
    while st:
        x=st.pop()
        for y in adj[x]:
            if col[y]<0: col[y]=1-col[x]; st.append(y)
    return col
def gen2(rng,t,name=None):
    name=name or list(HS)[rng.integers(len(HS))]; E,m=HS[name]; col=colour(E,m); flip=rng.integers(2); wmax=rng.integers(1,4)
    wt=lambda:float(rng.integers(1,wmax+1)); base=2+t; W=np.zeros((base+2*m,)*2)
    def e(a,b,w): W[a,b]+=w; W[b,a]+=w
    perm=list(rng.permutation(m)); nT=min(t,m); rep=rng.random()<.3
    tl=[None]*m
    for k,x in enumerate(perm):
        if k<nT: tl[x]=2+k
        elif rep and rng.random()<.5: tl[x]=2+int(rng.integers(t))
    adj=[[] for _ in range(m)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    for a,b in E: e(base+a,base+b,wt())
    for x in range(m):
        up=(col[x]^flip)==0; e(0 if up else 1,base+x,float(rng.integers(1,4)) if len(adj[x])>2 or wmax>1 else 1.)
        if tl[x] is not None: e(base+x,tl[x],wt())
        else:
            z=base+m+x; e(base+x,z,wt()); near=sorted({tl[y] for y in adj[x] if tl[y] is not None}); oth=[k for k in range(2,2+t) if k not in near]
            for q in near: e(z,q,wt())
            k=max(0,3-len(near)) if rng.random()<.7 else int(rng.integers(0,len(oth)+1))
            for q in (rng.choice(oth,min(k,len(oth)),replace=False) if oth and k else []): e(z,int(q),wt())
            if rng.random()<.25: 
                y=int(rng.integers(m)); 
                if y!=x and tl[y] is None: e(z,base+m+y,wt())
    keep=[i for i in range(len(W)) if W[i].sum()>0 or i<base]; return W[np.ix_(keep,keep)],name
if __name__=='__main__':
    t=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); lim=float(sys.argv[3]); t0=time.time(); term=list(range(t+2)); full=(1<<(t+2))-1
    st={}; best={}; pool=[]; undec=0
    while time.time()-t0<lim:
        if pool and rng.random()<.4: r0,W0,name=pool[rng.integers(len(pool))]; W=mutate(W0,rng,t)
        else: W,name=gen2(rng,t)
        S,_=S_of(W,term,t); g=(S[1]+S[full&~2]-S[full&~3])/2; q=st.setdefault(name,[0,0,0,0]); q[0]+=1
        if g<=1e-6: continue
        q[1]+=1; r,g,L=own(S,t,W,term)
        if r<1e-3: continue
        q[2]+=1; pool.append((r,W,name)); pool=pool[-30:]
        for kk in (5,7):
            Ls=sorted(set(L[:kk])|{full&~3}); P=Stage(Ls,t)
            if P.ok:
                d=decide(S,t,Ls,maxstage=1,tlimit=15)
                if d[0]=='NOT':
                    q[3]+=1
                    if d[1]>best.get(name,0)+1e-5: best[name]=d[1]; print('*** NOT',name,'gap/g',round(float(d[1]),5),'own',round(r,4),'g',g,'n',len(W),'L',d[2],flush=True); np.save(f'NOT2_t{t}_{name}_{sys.argv[2]}.npy',W)
                    break
        else: undec+=1; np.save(f'own_t{t}_{sys.argv[2]}_{undec%40}.npy',W)
    print('RESULT t',t,'seed',sys.argv[2],'per shape [graphs,I>0,own-bad,NOT]',st,'best',best,'own-bad but not refuted',undec,round(time.time()-t0),'s',flush=True)
