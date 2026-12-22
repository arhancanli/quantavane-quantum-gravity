"""Referee test of Theorem A, written from the statement only (22 Dec 2026). No author code is used.
Instance: integer graph G, terminals A=0, B=1, T=2.., regions X_1..X_m. Look for G' with
 S'(AX_i) <= S(AX_i)-g,  S'(AZ) >= S(AZ)-g all Z,  S'(Y) = S(Y) all Y in T  (Y=T is AB).
G' may use every pair of: terminals, vertices of G outside a min cut K of AB, and one new vertex per label in {0,1}^m.
Lower bounds are added as violated cuts, so slack s>0 proves "no such G' on these vertices"; s=0 is re-checked with
exact integers from the statement (all min cuts by full enumeration)."""
import numpy as np, highspy, itertools, random, sys, time
from fractions import Fraction
from math import lcm
def bits(k): a=np.arange(1<<k); return np.stack([(a>>i)&1 for i in range(k)],1) if k else np.zeros((1,0),int)
def costs(W,nt,I,tau):                       # cost of every cut whose terminal side is tau, over all inner subsets I
    tau=np.asarray(tau); Wtt=W[:nt,:nt]; Wit=W[nt:,:nt]; Wii=W[nt:,nt:]
    q=I@Wii.sum(1)-((I@Wii)*I).sum(1)
    return q+I@Wit.sum(1)+(Wit@tau).sum()-2*(I@(Wit@tau))+tau@Wtt@(1-tau)
def regions(nt):                             # all sides without B, nonempty
    r=[]
    for a in (0,1):
        for z in itertools.product((0,1),repeat=nt-2):
            if a or any(z): r.append((a,0)+z)
    return r
def entropies(W,nt,I,R): return {r:costs(W,nt,I,r).min() for r in R}
def test(W,nt,Xs,rng,info=None,normal=True,maxit=400):
    W=2*np.asarray(W,dtype=np.int64); n=len(W); k=n-nt; I=bits(k); R=regions(nt); C={r:costs(W,nt,I,r) for r in R}
    S={r:int(c.min()) for r,c in C.items()}; T=(1,)*(nt-2); one=(0,)*(nt-2)
    lamB=S[(1,0)+T]; g2=S[(1,0)+one]+lamB-S[(0,0)+T]; assert g2>=0 and g2%2==0; g=g2//2
    if g==0: return 'g0',0
    c=C[(0,0)+T]; j=[i for i in np.flatnonzero(c==c.min())]; j=max(j,key=lambda i:I[i].sum()); inK=1-I[j]      # smallest K
    out=[v for v in range(k) if not inK[v]]; m=len(Xs); U=[]
    for X in Xs:
        r=(1,0)+tuple(X); U.append(I[rng.choice(list(np.flatnonzero(C[r]==S[r])))])
    lab=[l for l in itertools.product((0,1),repeat=m) if 0<sum(l)<m]; n2=nt+len(out)+len(lab)
    pos={l:nt+len(out)+i for i,l in enumerate(lab)}; pos[(1,)*m]=0; pos[(0,)*m]=1
    if info is not None: info['labels']=len({tuple(int(u[v]) for u in U) for v in range(k) if inK[v]}-{(0,)*m,(1,)*m}); info['inK']=int(inK.sum()); info['g']=g; info['out']=len(out)
    I2=bits(n2-nt)
    if normal:                               # checks the normal-form claims
        new=lambda v: v if v<nt else (nt+out.index(v-nt) if not inK[v-nt] else pos[tuple(int(u[v-nt]) for u in U)])
        labof=lambda v:(1,)*m if v==0 else (0,)*m if v==1 else tuple(int(u[v-nt]) for u in U)
        Wn=np.zeros((n2,n2),np.int64); isK=lambda v: v<2 or (v>=nt and inK[v-nt])
        for a in range(n):
            for b in range(a+1,n):
                if not W[a,b]: continue
                if isK(a) and isK(b):
                    x=list(labof(a)); y=labof(b); path=[tuple(x)]; o=[i for i in range(m) if x[i]!=y[i]]; rng.shuffle(o)
                    for i in o: x[i]=y[i]; path.append(tuple(x))
                    p=[pos[l] for l in path]
                else: p=[new(a),new(b)]
                for u,v in zip(p,p[1:]):
                    Wn[u,v]+=W[a,b]; Wn[v,u]+=W[a,b]
        Sn=entropies(Wn,nt,I2,R); assert all(Sn[r]>=S[r] for r in R),'normal form lowers a cut'
        assert all(Sn[r]==S[r] for r in R if r[0]==0) and all(Sn[(1,0)+tuple(X)]==S[(1,0)+tuple(X)] for X in Xs)
        assert Sn[(1,0)+one]+Sn[(1,0)+T]-Sn[(0,0)+T]>=g2
    Pi,Pj=np.triu_indices(n2,1); M=len(Pi); h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
    for _ in range(M+1): h.addVar(0,inf)
    h.changeColCost(M,1.0)
    def row(side,lo,hi,slack):
        side=np.asarray(side); ix=np.flatnonzero(side[Pi]!=side[Pj]).astype(np.int32); v=np.ones(len(ix))
        if slack: ix=np.append(ix,M).astype(np.int32); v=np.append(v,1.0)
        h.addRow(lo,hi,len(ix),ix,v)
    for r in R:                              # upper bounds
        if r[0]==0:
            ok=[i for i in np.flatnonzero(C[r]==S[r]) if not (I[i]*inK).any()]; assert ok,'no min cut of Y avoids K'
            row(list(r)+[I[ok[0]][v] for v in out]+[0]*len(lab),-inf,S[r],False)
    for i,X in enumerate(Xs): row([1,0]+list(X)+[U[i][v] for v in out]+[l[i] for l in lab],-inf,S[(1,0)+tuple(X)]-g,False)
    tgt={r:S[r]-(g if r[0] else 0) for r in R}; seen=set()
    for it in range(maxit):
        h.run(); 
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return 'infeasible',float('inf')
        x=np.array(h.getSolution().col_value); s=x[M]
        if s>1e-5: return 'infeasible',s
        W2=np.zeros((n2,n2)); W2[Pi,Pj]=x[:M]; W2+=W2.T; add=0
        for r in R:
            c=costs(W2,nt,I2,np.array(r,float)); 
            for j in np.argsort(c)[:3] if len(c)<2048 else [int(c.argmin())]:
                if c[j]<tgt[r]-1e-7 and (r,int(j)) not in seen: seen.add((r,int(j))); row(list(r)+list(I2[j]),tgt[r],inf,True); add+=1
        if not add: break
    else: return 'iteration limit',s
    for den in (12,120,5040,10**6):          # exact check from the statement
        fr=[Fraction(float(v)).limit_denominator(den) for v in x[:M]]; L=1
        for f in fr: L=lcm(L,f.denominator)
        if L>10**9: continue
        E=np.zeros((n2,n2),np.int64); E[Pi,Pj]=[int(f*L) for f in fr]; E+=E.T; S2=entropies(E,nt,I2,R)
        if all(S2[r]>=L*tgt[r] for r in R) and all(S2[r]==L*S[r] for r in R if r[0]==0) and all(S2[(1,0)+tuple(X)]<=L*tgt[(1,0)+tuple(X)] for X in Xs): return 'exact',0
    return 'float only',0
G7I=['u1','u2','u3','u4','v13','v14','v23','v24','v12','w1','w2']      # Ju-Czech graph, copied from hec6/bellx.py G7
G7E='u1v13 v13u3 u3v23 v23u2 u2v24 v24u4 u4v14 v14u1 u1v12 v12u2 u1w1 u2w2 u1A2 u2A2 u3A u4A v13B v14B v12B v23B v24B u3C u4C v13D w1D v14E w1E v23F w2F v24G w2G v12O w1O w2O'.split()
def g7(merge=None):
    import re
    T='ABCDEFGO'; t=[c for c in T if not (merge and c==merge[1])]; ids={c:i for i,c in enumerate(t)}
    if merge: ids[merge[1]]=ids[merge[0]]
    ids.update({v:len(t)+i for i,v in enumerate(G7I)}); n=len(t)+len(G7I); W=np.zeros((n,n),int)
    for e in G7E:
        a,b,w=re.fullmatch(r'(u\d|v\d\d|w\d)(u\d|v\d\d|w\d|[A-Z])(\d?)',e).groups() if not re.fullmatch(r'(v\d\d|u\d|w\d)([A-Z])(2)',e) else re.fullmatch(r'(v\d\d|u\d|w\d)([A-Z])(2)',e).groups()
        a,b=ids[a],ids[b]; W[a,b]+=int(w or 1); W[b,a]+=int(w or 1)
    return W,len(t),t
def reg(s,t): return tuple(int(c in s) for c in t[2:])
Q4=['CDE','EGO','DFO','CFG']
if __name__=='__main__':
    mode=sys.argv[1]; lim=float(sys.argv[2]); seed=int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); from collections import Counter; cnt=Counter(); worst=0; nl=Counter()
    print('START',mode,seed,time.ctime(),flush=True)
    if mode=='control':
        W,nt,t=g7(); r=regions(nt); S=entropies(W,nt,bits(len(W)-nt),r); e=lambda s:S[tuple(int(c in s) for c in t)] if 'B' not in s else S[tuple(int(c not in s) for c in t)]
        L=[(5,'ACDE'),(4,'BCDF'),(4,'BCEG'),(5,'ACFG')]; Rr=[(4,'B'),(2,'ADE'),(3,'ACEF'),(2,'BCDEF'),(1,'ACDG'),(2,'AFG'),(2,'BCEFG')]
        val=sum(c*e(s) for c,s in L)-sum(c*e(s) for c,s in Rr); bell=sum(c*(('A' in s)!=('B' in s)) for c,s in L)-sum(c*(('A' in s)!=('B' in s)) for c,s in Rr)
        print('I(A:B)=',e('A')+e('B')-e('AB'),' (14) on G7:',val,' (14) on Bell pair:',bell,' => any G\' with the four regions would have (14) <=',val-bell*(e('A')+e('B')-e('AB'))/2)
        for k in (3,4):
            for q in itertools.combinations(Q4,k): inf={}; print(k,'regions',q,test(W,nt,[reg(s,t) for s in q],rng,inf),inf,f'{time.time()-t0:.0f}s',flush=True)
        print('RESULT control done'); sys.exit()
    while time.time()-t0<lim:
        if mode=='random':
            nt=rng.choice([5,5,6,6,7]); k=rng.randint(3,6 if nt<7 else 5); n=nt+k; W=np.zeros((n,n),int); p=rng.uniform(.3,.8); top=rng.choice([1,2,3,9])
            for a in range(n):
                for b in range(max(a+1,nt),n):
                    if rng.random()<(p if a>=nt else p*(1.0 if a<2 else .6)): W[a,b]=W[b,a]=rng.randint(1,top)*(rng.choice([1,2]) if a<2 else 1)
            allX=list(itertools.product((0,1),repeat=nt-2)); Xs=[rng.choice(allX) for _ in range(3)]
            if rng.random()<.15: Xs[1]=Xs[0]
            if rng.random()<.1: Xs[2]=(0,)*(nt-2)
            if rng.random()<.1: Xs[1]=(1,)*(nt-2)
        else:                                 # structured: Ju-Czech graph, reweighted / merged / any three regions
            mer=rng.choice([None,None]+list(itertools.combinations('CDEFGO',2))); W,nt,t=g7(mer); n=len(W)
            if rng.random()<.8:
                for a,b in zip(*np.nonzero(np.triu(W))):
                    if rng.random()<.3: W[a,b]=W[b,a]=rng.randint(0,3)
            if mer is None and rng.random()<.6: Xs=[reg(s,t) for s in rng.sample(Q4,3)]
            else: Xs=[tuple(rng.randint(0,1) for _ in range(nt-2)) for _ in range(3)]
        inf={}; st,s=test(W,nt,Xs,rng,inf)
        if st!='g0': nl[inf['labels']]+=1
        cnt[st]+=1
        if st in('infeasible','iteration limit'): print('!!',st,s,nt,Xs,W.tolist(),flush=True)
    print('RESULT',mode,dict(cnt),'inner labels used in K:',dict(sorted(nl.items())),f'{time.time()-t0:.0f}s')
