"""Fewest separated negative regions that still give a failure on the six-terminal K4 graphs: drop regions greedily (their lower bound is removed)."""
import pickle,glob; from homo import *
def ext(s,c,T,D,g):         # full LP with given lower bounds T (dropped = -1)
    h=newlp(); [h.addVar(0,inf) for _ in range(M)]; h.addVar(-inf,inf); h.changeColCost(M,-1.0)
    for i in range(5): k=np.nonzero(DIR==i)[0]; k=np.append(k,M) if i<4 else k; h.addRow(-inf,float(D[i]),len(k),k.astype(np.int32),np.ones(len(k)))
    seen=set(); act=np.nonzero(T>0)[0]
    def add(idx,ms):
        n=0
        for i,m in zip(idx,ms):
            if (i,int(m)) in seen: continue
            seen.add((i,int(m))); k=np.nonzero(crossing([m])[0])[0]; k=np.append(k,M) if s.sep[i] else k; h.addRow(float(T[i]),inf,len(k),k.astype(np.int32),np.ones(len(k))); n+=1
        return n
    add(act,s.src[act]); add(act,~s.snk[act])
    for _ in range(100):
        h.run(); x=np.array(h.getSolution().col_value); V,a,b=mcut(x[:M],s.src[act],s.snk[act]); bad=np.nonzero(V+x[M]*s.sep[act]<T[act]-1e-6)[0]
        if len(bad)==0 or add(np.concatenate([act[bad]]*2),np.concatenate([a[bad],b[bad]]))==0: break
    return x[M]-g
rng=np.random.default_rng(3); s=Stage([3,5,9,6,10,12]); t0=time.time(); out=[]
G=[r['c'] for r in pickle.load(open('hits6.pkl','rb'))]
while time.time()-t0<130:
    c=G[rng.integers(len(G))]; S=s.S(c)[0]; T=S.copy(); D=[c[DIR==i].sum() for i in range(5)]; g=(S[0]+S[1]-S[2])/2; T[2]=-1; T[(s.sep==0)]=-1       # first try without ANY nonseparated lower bound
    st=ext(s,c,T,D,g)
    if st>-TOL: T=S.copy()
    for r in rng.permutation(np.nonzero(T>0)[0]):
        o=T[r]; T[r]=-1
        if ext(s,c,T,D,g)>-TOL: T[r]=o
    out.append((int(((T>0)&(s.sep>0)).sum()),int(((T>0)&(s.sep==0)).sum())))
print('RESULT (separated negative, other negative) in minimal failures:',sorted(out),f'{time.time()-t0:.0f}s')
