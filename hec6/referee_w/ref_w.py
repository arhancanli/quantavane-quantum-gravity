"""Referee's own test of Theorem W (written from the statement in QG1_LANE3.md sections 1-2 only). Exact integers.
Vertices: 0=A, 1=B, 2..t+1 = T (all other terminals, purifier included), then inner vertices. A cut = bit mask of its A-type side."""
import sys, random, itertools, time
from fractions import Fraction
import numpy as np
class Gr:
    def __init__(s,nt,n,E): s.nt=nt; s.n=n; s.E=[(u,v) for u,v,_ in E]; s.w=[w for *_,w in E]; s.m=np.arange(1<<n,dtype=np.int32); s.X={}
    def col(s,i):
        if i not in s.X: u,v=s.E[i]; s.X[i]=(((s.m>>u)^(s.m>>v))&1).astype(np.int8)
        return s.X[i]
    def vals(s,w=None):
        w=s.w if w is None else w; assert max(w)<2**45; r=np.zeros(len(s.m),np.int64)
        for i,c in enumerate(w):
            if c: r+=np.multiply(s.col(i),c,dtype=np.int64)
        return r
    def S(s,v): return v.reshape(-1,1<<s.nt).min(0)          # by region mask
def smallestK(G,v,S):
    mk=G.m[((G.m&((1<<G.nt)-1))==3)&(v==S[3])]; return int(np.bitwise_and.reduce(mk)),[int(x) for x in mk]
def comps(V,E):
    p={x:x for x in V}
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in E: p[f(a)]=f(b)
    return {x:f(x) for x in V}
def excess(V,E):                                             # sum over components of max(0, edges-vertices); 0 <=> at most one loop each
    c=comps(V,E); r=0; mx=0
    for k in set(c.values()):
        e=sum(c[a]==k for a,b in E); vv=sum(c[x]==k for x in V); r+=max(0,e-vv); mx=max(mx,e-vv+1)
    return r,mx
def inner(G,w,K):
    V=[x for x in range(2,G.n) if K>>x&1]; ids=[i for i,(a,b) in enumerate(G.E) if w[i] and a!=b and a in V and b in V]; return V,ids
def tightAX(G,v,S):
    r=G.m&((1<<G.nt)-1); return G.m[((r&3)==1)&(v==S[r])]
def allowed(G,w,K,T):
    adj={}; bl=0
    for i,(a,b) in enumerate(G.E):
        if not w[i] or a==b or not(K>>a&1 and K>>b&1): continue
        z=0
        for x,y in((a,b),(b,a)):
            if (((T>>y)&1)&(~(T>>x)&1)).any(): z+=1
            else: adj.setdefault(x,[]).append((y,i))
        bl+=z==2
    return adj,bl
def reach(adj):
    par={0:None}; q=[0]
    for x in q:
        for y,i in adj.get(x,[]):
            if y not in par: par[y]=(x,i); q.append(y)
    return par
def extract(G,limit=400):
    """repeat: smallest K, allowed path, largest exact step. returns (scale, weights, g left, stats)"""
    w=list(G.w); sc=1; reg=G.m&((1<<G.nt)-1); sep=((reg&3)==1)|((reg&3)==2); st=dict(steps=0,blocked=0)
    v=G.vals(w); S=G.S(v)
    for it in range(limit):
        g2=int(S[1]+S[2]-S[3])
        if g2==0: return sc,w,0,st,None
        K,_=smallestK(G,v,S); T=tightAX(G,v,S); adj,bl=allowed(G,w,K,T); st['blocked']+=bl>0; par=reach(adj)
        if 1 not in par: return sc,w,Fraction(g2,2*sc),st,(K,set(par),T,v,S)
        P=[]; x=1
        while par[x]: P.append(par[x][1]); x=par[x][0]
        k=sum(G.col(i).astype(np.int16) for i in P); sl=v-S[reg]; d=Fraction(min(w[i] for i in P))
        for kk in range(1,len(P)+1):
            a=sl[sep&(k==kk)]; b=sl[(~sep)&(k==kk)]
            if kk>1 and len(a): d=min(d,Fraction(int(a.min()),kk-1))
            if len(b): d=min(d,Fraction(int(b.min()),kk))
        assert d>0,'Step 1 or 2 fails: no positive step'
        q=d.denominator; w=[c*q for c in w]; sc*=q
        for i in P: w[i]-=d.numerator
        st['steps']+=1; v=G.vals(w); S2=G.S(v); bell=np.array([1 if (r&3) in(1,2) else 0 for r in range(1<<G.nt)])
        assert (S2==S*q-d.numerator*bell).all(),'step not exact'; S=S2
    return sc,w,Fraction(int(S[1]+S[2]-S[3]),2*sc),st,'limit'
def maxflow(n,E,w,src,snk):                                  # independent min cut (plain augmenting paths, python ints)
    N=n+2; C=[[0]*N for _ in range(N)]
    for (a,b),c in zip(E,w):
        if a!=b: C[a][b]+=c; C[b][a]+=c
    big=sum(w)+1
    for x in src: C[n][x]=big
    for x in snk: C[x][n+1]=big
    f=0
    while 1:
        p={n:None}; q=[n]
        for x in q:
            for y in range(N):
                if C[x][y]>0 and y not in p: p[y]=x; q.append(y)
        if n+1 not in p: return f
        d=big; y=n+1
        while p[y] is not None: d=min(d,C[p[y]][y]); y=p[y]
        y=n+1
        while p[y] is not None: C[p[y]][y]-=d; C[y][p[y]]+=d; y=p[y]
        f+=d
def star_test(G,w,v,S,K,T,rng,R=None):
    """inequality (*) for a random R and random tight cuts. returns slack or None"""
    V=[x for x in range(G.n) if K>>x&1]; kE=[i for i,(a,b) in enumerate(G.E) if w[i] and a!=b and a in V and b in V]
    if R is None:
        nA={b if a==0 else a for a,b in(G.E[i] for i in kE) if 0 in(a,b)}; nB={b if a==1 else a for a,b in(G.E[i] for i in kE) if 1 in(a,b)}
        if nA&nB or 1 in nA: return None
        R={0}|nA|{x for x in V if x>1 and x not in nA|nB and rng.random()<.5}
    Q=set(V)-set(R); D=[(a,b,w[i]) if a in R else (b,a,w[i]) for i in kE for a,b in[G.E[i]] if (a in R)!=(b in R)]
    c1=comps([x for x in R if x!=0],[G.E[i] for i in kE if set(G.E[i])<=set(R)-{0}]); c2=comps([x for x in Q if x!=1],[G.E[i] for i in kE if set(G.E[i])<=Q-{1}])
    tot=sum(c for *_,c in D); g2=int(S[1]+S[2]-S[3])
    for c,side in((c1,0),(c2,1)):
        for N in set(c.values()):
            C=int(rng.choice(T)); tot-=sum(ww for x,y,ww in D if c.get((x,y)[side])==N and not C>>x&1 and C>>y&1)
    return 2*tot-g2
def rnd(rng,extra):
    """wedge-like random graph: u's at A, v's at B, forest plus `extra` loops, outer vertices, terminals"""
    t=rng.choice([2,3,3,4,4,5]); k=rng.randint(2,9-(t>4)); o=rng.randint(0,2); n=2+t+k+o; In=list(range(2+t,2+t+k)); E=[]; W=rng.choice([1,1,2,3])
    r=lambda:rng.randint(1,W)
    for j,x in enumerate(In[1:],1):
        if rng.random()<.93: E.append((rng.choice(In[max(0,j-rng.choice([1,1,2,9])):j]),x,r()))
    for _ in range(extra):
        if k>2: a,b=rng.sample(In,2); E.append((a,b,r()))
    side=rng.random()<.75
    for j,x in enumerate(In):
        dg=sum(e[2] for e in E if x in e[:2])
        z=rng.random()
        if side: to=j%2 if rng.random()<.9 else 1-j%2; c=max(1,dg+rng.choice([-2,-1,-1,0,1])); E.append((to,x,c))
        else:
            if z<.4: E.append((0,x,r()))
            elif z<.8: E.append((1,x,r()))
        for _ in range(rng.choice([0,1,1,2,2,3])): E.append((rng.randrange(2,2+t),x,r()))
    for x in range(2+t+k,n):
        for y in rng.sample(range(2,2+t+k),min(3,t+k)): E.append((y,x,r()))
    if rng.random()<.1: E.append((0,rng.randrange(1,2+t),1))
    if rng.random()<.1: E.append((In[0],In[0],2))              # self loop: must not matter
    return Gr(2+t,n,E)
def tree(rng):
    """Ju-Czech setting: a tree with many external leaves per party, A and B included; then externals of one party are glued"""
    t=rng.choice([3,4,5]); k=rng.randint(3,9); In=list(range(2+t,2+t+k)); E=[(In[rng.randrange(max(0,j-2),j)],In[j],rng.randint(1,3)) for j in range(1,k)]
    for x in In:
        for _ in range(rng.choice([1,2,2,3])): E.append((rng.choice([0,0,1,1]+list(range(2,2+t))),x,rng.randint(1,3)))
    return Gr(2+t,2+t+k,E)
def main(sec,seed,hardmode=False):
    rng=random.Random(seed); t0=tp=time.time(); c=dict(ctrl_bad=0,graphs=0,class_=0,class_blocked=0,extracted=0,flowcheck=0,trees=0,trees_ok=0,star=0,star_tight=0,star_bad=0,multi=0,multi_stall=0,b1_bad=0,b1_tight=0,limit=0,stall_star_bad=0,two_stall=0)
    while time.time()-t0<sec:
        kind=rng.random(); isT=kind<.2; G=tree(rng) if isT else rnd(rng,rng.choice([0,1,1,2,2,3]))
        if hardmode: G=hard(rng); isT=False
        if G.n>(16 if hardmode else 13): continue
        v=G.vals(); S=G.S(v)
        if S[1]+S[2]-S[3]<=0: continue
        if time.time()-tp>5: tp=time.time(); print('PROGRESS',c,flush=True)
        c['graphs']+=1; K,allK=smallestK(G,v,S); T=tightAX(G,v,S); V,ids=inner(G,G.w,K); par=len(ids); ex,mx=excess(V,[G.E[i] for i in ids])
        for _ in range(3):
            K2=rng.choice(allK); s=star_test(G,G.w,v,S,K2,T,rng)
            if s is not None: c['star']+=1; c['star_tight']+=s==0; c['star_bad']+=s<0
        anyc=G.m[(G.m&3)==1]; z=star_test(G,G.w,v,S,K,anyc,rng); c['ctrl_bad']+=(z is not None and z<0)
        sc,w,left,st,info=extract(G)
        if info=='limit': c['limit']+=1; continue
        assert all(b<=a*sc for a,b in zip(G.w,w)) and all(b==a*sc for i,(a,b) in enumerate(zip(G.w,w)) if not all(K>>x&1 for x in G.E[i]))
        g2=int(S[1]+S[2]-S[3]); bell=np.array([(r&3) in(1,2) for r in range(1<<G.nt)]).astype(np.int64)
        assert (2*G.S(G.vals(w))==2*S*sc-int((Fraction(g2,2)-left)*2*sc)*bell).all()
        if ex==0:
            c['class_']+=1; c['class_blocked']+=st['blocked']>0; c['extracted']+=left==0
            if isT: c['trees']+=1; c['trees_ok']+=left==0
            if left: print('COUNTEREXAMPLE',G.nt,G.n,list(zip(G.E,G.w)),left)
            if rng.random()<.03:
                for r in range(1,(1<<G.nt)-1):
                    a=[x for x in range(G.nt) if r>>x&1]; b=[x for x in range(G.nt) if not r>>x&1]
                    assert 2*maxflow(G.n,G.E,w,a,b)==2*sc*int(S[r])-g2*sc*int(bell[r])
                c['flowcheck']+=1
        else:
            c['multi']+=1; m=max(G.w[i] for i in ids); c['b1_bad']+=left>ex*m; c['b1_tight']+=(left>0 and left==ex*m)
            if left:
                c['multi_stall']+=1; c['two_stall']+=mx==2; KK,R,T2,v2,S2=info
                for _ in range(3): s=star_test(G,w,v2,S2,KK,T2,rng,R); c['stall_star_bad']+=(s is None or s<0)
    print('RESULT random',c,flush=True)
def hard(rng):
    """near the known failure: mutants of the Ju-Czech graph, and balanced two-loop wedges with outer weight 1 per inner vertex"""
    O2=['u1','v13','u3','v23','u2','v24','u4','v14']; mode=rng.random()
    if mode<.5:
        In=[(O2[i],O2[(i+1)%8],1) for i in range(8)]+[('u1','v12',1),('v12','u2',1)]; AB={'u1':2,'u2':2,'u3':1,'u4':1,'v13':1,'v14':1,'v12':1,'v23':1,'v24':1}
        out=[('u3','C'),('u4','C'),('v13','D'),('v14','E'),('v23','F'),('v24','G'),('v12','O')]; w1=[('w1',x) for x in('u1','D','E','O')]; w2=[('w2',x) for x in('u2','F','G','O')]
        tm=list('CDEFGO'); mp={x:x for x in tm}
        for _ in range(rng.choice([0,0,1,1,2])):
            p,q=rng.sample(tm,2); mp={k:(p if z==q else z) for k,z in mp.items()}
        out=[(a,b,1) for a,b in out+w1+w2]
        if rng.random()<.3 or len(set(mp.values()))==6: out=[e for e in out if e[0]!='w1']+[('u1',rng.choice(tm),1)]
        if len(set(mp.values()))>=5: out=[e for e in out if e[0]!='w2']+[('u2',rng.choice(tm),1)]
        out=[(mp.get(a,a),mp.get(b,b),w) for a,b,w in out]
    else:
        k=rng.choice([5,6,7,7,8]); vs=[(('u' if j%2==0 else 'v')+str(j)) for j in range(k)]; U=[x for x in vs if x[0]=='u']; V=[x for x in vs if x[0]=='v']
        al=[(a,b) for a in U for b in V]; rng.shuffle(al)
        for _ in range(200):
            In=rng.sample(al,min(len(al),k+1))
            if len(set(comps(vs,In).values()))==1 and all(sum(x in e for e in In)>=2 for x in vs): break
        In=[(a,b,1) for a,b in In]; AB={x:max(0,sum(x in e[:2] for e in In)-1) for x in vs}; t=rng.choice([4,5,6]) if k<8 else rng.choice([4,5]); tm=['t%d'%i for i in range(t)]
        out=[(x,rng.choice(tm),1) for x in vs]
        if rng.random()<.5: a,b=rng.sample(vs,2); y=rng.sample(tm,min(3,t)); out=[e for e in out if e[0] not in(a,)]+[(a,'w1',1)]+[('w1',z,1) for z in y]
    z=rng.random(); L=1
    for _ in range(rng.choice([0,0,1,2])):                       # cut loops open, keep or lower the A/B weight
        e=rng.choice(In); In=[f for f in In if f!=e]
        if rng.random()<.4: x=rng.choice(e[:2]); AB[x]=max(0,AB[x]-1)
    if z<.6:
        L=rng.choice([1,2,3]); In=[(a,b,L*w) for a,b,w in In]; out=[(a,b,L*w) for a,b,w in out]; AB={x:L*w for x,w in AB.items()}
        for _ in range(rng.choice([1,1,2,3])):
            q=rng.random()
            if q<.4: x=rng.choice(list(AB)); AB[x]=max(0,AB[x]+rng.choice([-1,1]))
            elif q<.7: j=rng.randrange(len(In)); a,b,w=In[j]; In[j]=(a,b,max(1,w+rng.choice([-1,1])))
            else: j=rng.randrange(len(out)); a,b,w=out[j]; out[j]=(a,b,max(1,w+rng.choice([-1,1])))
    E=In+out+[(x,'A' if x[0]=='u' else 'B',w) for x,w in AB.items() if w]; nm={'A':0,'B':1}; names={x for e in E for x in e[:2]}; T=sorted(x for x in names if x[0] in 'CDEFGOt')
    for x in T+sorted(x for x in names if x[0] in 'uvw'): nm[x]=len(nm)
    return Gr(2+len(T),len(nm),[(nm[a],nm[b],w) for a,b,w in E])
G7_int=['u1','u2','u3','u4','v13','v14','v23','v24','v12','w1','w2']
OCT=['u1','v13','u3','v23','u2','v24','u4','v14']
def g7():
    nm={x:i for i,x in enumerate(['A','B','C','D','E','F','G','O']+G7_int)}; e=[(OCT[i],OCT[(i+1)%8],1) for i in range(8)]+[('u1','v12',1),('v12','u2',1),('u1','w1',1),('u2','w2',1),('u1','A',2),('u2','A',2),('u3','A',1),('u4','A',1)]
    e+=[(x,'B',1) for x in('v13','v14','v12','v23','v24')]+[('u3','C',1),('u4','C',1),('v13','D',1),('w1','D',1),('v14','E',1),('w1','E',1),('v23','F',1),('w2','F',1),('v24','G',1),('w2','G',1),('v12','O',1),('w1','O',1),('w2','O',1)]
    import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
    src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','bellx.py')).read(); i=src.index('G7=('); j=src.index("if __name__",i); ns={}; exec(src[i:j],ns); I2,E2=ns['G7']
    key=lambda L:sorted((min(a,b),max(a,b),w) for a,b,w in L); print('G7 equals the graph read off Figure 1 (octagon, diameter, two arms):',key(e)==key(E2))
    G=Gr(8,19,[(nm[a],nm[b],w) for a,b,w in e]); v=G.vals(); S=G.S(v); K,allK=smallestK(G,v,S); inv={i:x for x,i in nm.items()}
    print('G7: 2g=I(A:B)=',int(S[1]+S[2]-S[3]),' number of AB min cuts',len(allK))
    for k in allK: V,ids=inner(G,G.w,k); print('  K inner =',[inv[x] for x in V],'edges',len(ids),'vertices',len(V),'excess',excess(V,[G.E[i] for i in ids]))
    sc,w,left,st,info=extract(G); print('G7: extraction steps',st['steps'],'g left',left,'(must be 1: theorem fails with two loops)'); KK,R,T,v2,S2=info
    print('   R =',[inv[x] for x in sorted(R)],' (*) slack x2 over 300 random choices: min',min(star_test(G,w,v2,S2,KK,T,random.Random(i),R) for i in range(300)))
    Dd=[(a,b) if a in R else (b,a) for a,b in G.E if KK>>a&1 and KK>>b&1 and (a in R)!=(b in R)]; best=0
    for z in V:                                             # here every component N is a single inner vertex
        rv=sum((((T>>x)&1)==0)&(((T>>y)&1)==1) for x,y in Dd if z in(x,y)); best+=int(rv.max())
    print('   D edges',len(Dd),' best (*) bound: c(D)-sum max rev =',len(Dd)-best,'>= g = 1')
    reg=lambda s:sum(1<<nm[x] for x in s); L=[(5,'ACDE'),(4,'BCDF'),(4,'BCEG'),(5,'ACFG')]; Rr=[(4,'B'),(2,'ADE'),(3,'ACEF'),(2,'BCDEF'),(1,'ACDG'),(2,'AFG'),(2,'BCEFG')]
    print('   (14) on S:',sum(a*int(S[reg(s)]) for a,s in L)-sum(a*int(S[reg(s)]) for a,s in Rr),' (14) on Bell AB:',sum(a*(('A' in s)!=('B' in s)) for a,s in L)-sum(a*(('A' in s)!=('B' in s)) for a,s in Rr))
def papermap():
    import re
    L=[5,4,4,5]; mult=[4,2,3,2,1,2,2]; tx=open(__import__('os').environ['QG_ROOT']+'/external/lit/2611.21726.txt').read(); i=tx.index('The contraction map, which establishes'); b=re.findall(r'^\s*([01]{4}|[01]{16})\s*$',tx[i:i+3000],re.M)
    f={}; 
    for p,q in zip(b[::2],b[1::2]): f[p]=q
    Rr=['B']*4+['ADE']*2+['ACEF']*3+['BCDEF']*2+['ACDG']+['AFG']*2+['BCEFG']*2; Ls=['ACDE','BCDF','BCEG','ACFG']
    good=len(f)==16 and all(sum(L[i]*(x[i]!=y[i]) for i in range(4))>=sum(a!=c for a,c in zip(f[x],f[y])) for x in f for y in f)
    bd=all(f[''.join(str(int(z in s)) for s in Ls)]==''.join(str(int(z in s)) for s in Rr) for z in 'ABCDEFGO'); print('   paper map: 16 rows, contraction',good,' boundary conditions',bd)
def moves():
    # tables, all states; u on = A side
    bad=[(a,b,-(1-a)-b+(a!=b)) for a in(0,1) for b in(0,1)]; print('H0 (u on,v on,change/d):',bad)
    def table(p,q,E):                                         # E list of (i,j): u_i v_j ; returns list of (a,b,r,change,state)
        du=[sum(e[0]==i for e in E) for i in range(p)]; dv=[sum(e[1]==j for e in E) for j in range(q)]; out=[]
        for s in itertools.product((0,1),repeat=p+q):
            U,Vv=s[:p],s[p:]; ch=-sum(du[i]-1 for i in range(p) if not U[i])-sum(dv[j]-1 for j in range(q) if Vv[j])-sum(U[i]!=Vv[j] for i,j in E)
            hs=[sum(x!=h for x in s)+(abs(p-q) if (q>p and h==0) or (p>q and h==1) else 0) for h in(0,1)]
            out.append((p-sum(U),sum(Vv),sum((not U[i]) and Vv[j] for i,j in E),ch+min(hs),s))
        return out
    H1=table(2,2,[(0,0),(0,1),(1,0),(1,1)]); print('H1 formula -2+2min(a,b)-2ab ok:',all(c==-2+2*min(a,b)-2*a*b for a,b,r,c,s in H1),' -2 exactly when r<=1:',all((c==-2)==(r<=1) for a,b,r,c,s in H1),' changes',sorted({c for *_,c,_ in H1}))
    H2=table(2,2,[(0,0),(0,1),(1,0)]); print('H2 formula ok:',all(c==-1+2*(min(a,b)-r) for a,b,r,c,s in H2),' -1 exactly when r<=1 and not the named state:',all((c==-1)==(r<=1 and s!=(1,0,0,1)) for a,b,r,c,s in H2),' named state change',[c for *_,c,s in H2 if s==(1,0,0,1)])
    n=ns=badc=0
    for p in range(1,5):
        for q in range(1,5):
            if p*q>12: continue
            al=[(i,j) for i in range(p) for j in range(q)]
            for m in range(1,1<<len(al)):
                E=[al[k] for k in range(len(al)) if m>>k&1]
                if len(E)<p+q-1 or len(set(comps(range(p+q),[(i,p+j) for i,j in E]).values()))>1: continue
                n+=1
                if p*q==12 and n%7: continue
                for a,b,r,c,s in table(p,q,E): ns+=1; badc+=c!=-(len(E)-max(p,q))+2*(min(a,b)-r)
    print('general star move: connected bipartite H (p,q<=4, pq<=12; every 7th at pq=12) listed',n,'states',ns,'bad',badc)
    # H with a u-u edge: triangle u1 u2 v (degree 2 each), p=2,q=1,e=3
    r=[]
    for s in itertools.product((0,1),repeat=3):
        ed=[(0,1),(0,2),(1,2)]; ch=-(1-s[0])-(1-s[1])-s[2]-sum(s[i]!=s[j] for i,j in ed)+min(sum(x!=h for x in s)+(1 if h==1 else 0) for h in(0,1)); a=2-s[0]-s[1]; b=s[2]; rr=sum((not s[i]) and s[2] for i in(0,1)); r.append((s,ch,-(3-2)+2*(min(a,b)-rr)))
    print('H = triangle with a u-u edge: (state, true change, formula) that differ:',[x for x in r if x[1]!=x[2]])
def moves_graph(sec,seed):
    rng=random.Random(seed); t0=time.time(); cnt={'H0':[0,0],'H1':[0,0],'H2':[0,0]}; bad=0; Z=1000
    while time.time()-t0<sec:
        G=rnd(rng,rng.choice([0,1,2,3,4])); 
        if G.n>11: continue
        E={}
        for (a,b),w in zip(G.E,G.w):
            if a!=b: E[min(a,b),max(a,b)]=E.get((min(a,b),max(a,b)),0)+w*Z
        G=Gr(G.nt,G.n,[(a,b,w) for (a,b),w in E.items()]); v=G.vals(); S=G.S(v)
        if S[1]+S[2]-S[3]<=0: continue
        K,_=smallestK(G,v,S); T=tightAX(G,v,S); KI=[x for x in range(G.nt,G.n) if K>>x&1]; U=[x for x in KI if (0,x) in E]; Vv=[x for x in KI if (1,x) in E]; on=lambda x:((T>>x)&1).astype(bool); pr=lambda a,b:(min(a,b),max(a,b))
        def apply(name,ch,h,amt,cond):
            nonlocal bad
            cnt[name][0]+=1
            F=dict(E)
            for k,dv in ch: F[k]=F.get(k,0)+dv
            n=G.n
            if h:
                for x in h: F[x,n]=1
                n+=1
            H=Gr(G.nt,n,[(a,b,w) for (a,b),w in F.items()]); assert min(H.w)>=0; S2=H.S(H.vals()); okk=all(int(S2[r])==int(S[r])-(amt if (r&3) in(1,2) else 0) for r in range(1<<G.nt)); cnt[name][1]+=okk
            if cond and not okk: bad+=1; print('MOVE FAILS',name,E)
        for u in U:
            for w in Vv:
                if u!=w and not (on(u)&~on(w)).any(): apply('H0',[((0,u),-1),((1,w),-1),(pr(u,w),1)],None,1,1)
        if len(KI)>=4:
            for q in itertools.permutations(KI,4):
                u,u2,w,w2=q; back=lambda x,y:(~on(x)&on(y)).astype(int)
                e4=[pr(u,w),pr(u,w2),pr(u2,w),pr(u2,w2)]
                if u<u2 and w<w2 and all(k in E for k in e4) and u in U and u2 in U and w in Vv and w2 in Vv:
                    if (back(u,w)+back(u,w2)+back(u2,w)+back(u2,w2)<2).all(): apply('H1',[(k,-1) for k in e4]+[((0,u),-1),((0,u2),-1),((1,w),-1),((1,w2),-1)],q,2,1)
                if all(k in E for k in e4[:3]) and u in U and w in Vv:     # u2,w2 need not touch A,B
                    if (back(u,w)+back(u,w2)+back(u2,w)<2).all() and not (on(u)&on(w2)&~on(u2)&~on(w)).any(): apply('H2',[(k,-1) for k in e4[:3]]+[((0,u),-1),((1,w),-1)],q,1,1)
    print('RESULT moves on graphs [applied, exact]:',cnt,'failures',bad,flush=True)
if __name__=='__main__':
    import resource
    what=sys.argv[1]; print('START',what,time.strftime('%H:%M:%S'),flush=True)
    if what=='moves': moves()
    if what=='g7': papermap(); g7()
    if what=='random': main(float(sys.argv[2]),int(sys.argv[3]))
    if what=='hard': main(float(sys.argv[2]),int(sys.argv[3]),True)
    if what=='mgraph': moves_graph(float(sys.argv[2]),int(sys.argv[3]))
    print('END',time.strftime('%H:%M:%S'),'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,flush=True)
