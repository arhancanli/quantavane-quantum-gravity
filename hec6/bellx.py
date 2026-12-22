"""Bell extraction on a graph. Terminals 0..N (N = purifier), A=0, B=1. S = min cuts, gamma=I(A:B)/2, target S - gamma*bell(A,B).
reweight(): LP over all nonnegative weights on pairs of the graph's own vertices. Success proves the target is realisable;
failure only means these vertices are not enough (then the full vertex-type LP in rt.py decides)."""
import numpy as np, highspy, itertools
def cutmat(N,n):                                   # all 0/1 sides; rows grouped by region mask 1..2^N-1 (purifier side 0)
    k=n-N-1; a=np.arange(1<<k); I=np.stack([(a>>i&1) for i in range(k)],1) if k else np.zeros((1,0),int)
    return I.astype(np.float32)
def entropies(N,n,W,I,extra=None):
    """min cut for each region + minimiser; W symmetric float matrix; returns S[mask], arg"""
    nt=N+1; Wtt=W[:nt,:nt]; Wti=W[:nt,nt:]; Wii=W[nt:,nt:]; di=Wii.sum(1); q=(I@di)-((I@Wii)*I).sum(1); toI=I@Wti.T
    S=np.zeros(1<<N); arg=np.zeros(1<<N,int); ti=Wti.sum(1); col=Wti
    for m in range(1,1<<N):
        t=np.array([m>>i&1 for i in range(N)]+[0],np.float32)
        base=t@Wtt@(1-t); c=q+(t@ti)+ (I@(Wti.sum(0))) - 2*(toI@t) + base; j=int(c.argmin()); S[m]=c[j]; arg[m]=j
    return S,arg
def reweight(N,n,W,tol=1e-4,maxit=200):
    I=cutmat(N,n); S,arg=entropies(N,n,W,I); g=(S[1]+S[2]-S[3])/2
    if g<=0: return None
    T=S.copy()
    for m in range(1,1<<N):
        if (m&1)!=(m>>1&1): T[m]-=g
    P=[(i,j) for i in range(n) for j in range(i+1,n)]; Pi=np.array([p[0] for p in P]); Pj=np.array([p[1] for p in P]); M=len(P); q=(1<<N)-1
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); inf=highspy.kHighsInf
    for e in range(M): h.addVar(0,inf)
    h.addVar(0,inf); h.changeColCost(M,1.0)            # single slack: worst shortfall
    def side(m,j): return np.concatenate([[m>>i&1 for i in range(N)],[0],I[j]]).astype(int)
    seen=set()
    def cut(m,j):
        if (m,j) in seen: return 0
        seen.add((m,j)); s=side(m,j); c=np.append(np.nonzero(s[Pi]!=s[Pj])[0],M).astype(np.int32); h.addRow(T[m],inf,len(c),c,np.ones(len(c))); return 1
    for m in range(1,q+1):
        s=side(m,arg[m]); c=np.nonzero(s[Pi]!=s[Pj])[0].astype(np.int32); h.addRow(-inf,T[m],len(c),c,np.ones(len(c))); cut(m,arg[m]); cut(m,0); cut(m,len(I)-1)
    for it in range(maxit):
        h.run(); x=np.array(h.getSolution().col_value); t=x[M]
        if t>tol: return dict(ok=False,gap=t,S=S,T=T,gamma=g,it=it)
        V=np.zeros((n,n),np.float32); V[Pi,Pj]=x[:M]; V[Pj,Pi]=x[:M]; S2,a2=entropies(N,n,V,I); new=sum(cut(m,a2[m]) for m in range(1,q+1) if S2[m]<T[m]-tol)
        if not new: return dict(ok=True,gap=0,S=S,T=T,gamma=g,it=it,W=V)
    return dict(ok=None,S=S,T=T,gamma=g,it=it)
def build(N,internal,edges,name):                     # name: dict label->terminal index; edges (u,v,w) on labels
    ids={k:N+1+i for i,k in enumerate(internal)}; ids.update(name); n=N+1+len(internal); W=np.zeros((n,n),np.float32)
    for u,v,w in edges:
        a,b=ids[u],ids[v]
        if a!=b: W[a,b]+=w; W[b,a]+=w
    return n,W
G7=(['u1','u2','u3','u4','v13','v14','v23','v24','v12','w1','w2'],
 [('u1','v13',1),('v13','u3',1),('u3','v23',1),('v23','u2',1),('u2','v24',1),('v24','u4',1),('u4','v14',1),('v14','u1',1),('u1','v12',1),('v12','u2',1),('u1','w1',1),('u2','w2',1),
  ('u1','A',2),('u2','A',2),('u3','A',1),('u4','A',1),('v13','B',1),('v14','B',1),('v12','B',1),('v23','B',1),('v24','B',1),('u3','C',1),('u4','C',1),('v13','D',1),('w1','D',1),('v14','E',1),('w1','E',1),
  ('v23','F',1),('w2','F',1),('v24','G',1),('w2','G',1),('v12','O',1),('w1','O',1),('w2','O',1)])
if __name__=='__main__':
    import time
    n,W=build(7,*G7,dict(zip('ABCDEFGO',range(8)))); t=time.time(); r=reweight(7,n,W); print('seven-party control: I(A:B)=',2*r['gamma'],'reweight ok:',r['ok'],'gap',round(float(r['gap']),4),f'{time.time()-t:.1f}s')
    L='CDEFGO'
    for p,q in itertools.combinations(L,2):
        lab=[x for x in L if x!=q]; nm={'A':0,'B':1}; nm.update({x:i+2 for i,x in enumerate(lab)}); nm[q]=nm[p]; n,W=build(6,*G7,nm); t=time.time(); r=reweight(6,n,W)
        print('merge',p,q,'I=',2*r['gamma'] if r else 0,'reweight ok:',r and r['ok'],'gap',r and round(float(r['gap']),4),f'{time.time()-t:.1f}s',flush=True)
