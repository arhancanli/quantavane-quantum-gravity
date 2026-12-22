"""Hostile referee, part 1 (exact, standard library). Own code; only hec6/method/verify_cert.py is imported, as the object under attack.
A: label enumeration against brute force. B: Theorem A/B on random graphs with zero weights, isolated parts, zero entropies, every purifier.
C: malformed certificates. D: well-formed forgeries."""
import sys, os, json, random, itertools, copy
H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(H,'method')); import verify_cert as VC
rg=random.Random(20261222)
def frame(S,N,o):                                        # own relabelling: party o plays the purifier, slot o then holds the old purifier
    F=(1<<N)-1
    def ent(X): X=X if N not in X else set(range(N+1))-X; return S[sum(1<<i for i in X)] if X else 0
    return [0]+[ent({(N if i==o else i) for i in range(N) if m>>i&1}) for m in range(1,F+1)]
_L={}
def lab_all(N):                                          # all monotone + disjoint-exclusion labels, by adding regions in order of the mask
    if N not in _L:
        out=[0]
        for J in range(1,1<<N):
            new=[]
            for x in out:
                must=any(J>>b&1 and x>>(J&~(1<<b))&1 for b in range(N) if J&~(1<<b)); bad=any(x>>K&1 and not K&J for K in range(1,J))
                if not must: new.append(x)
                if not bad: new.append(x|1<<J)
            out=new
        _L[N]=out
    return _L[N]
def sat(S,N): return [(J,K) for J in range(1,1<<N) for K in range(J+1,1<<N) if J&K not in (J,K) and S[J]+S[K]==S[J|K]+S[J&K]]
def lab(S,N):
    q=sat(S,N); return sorted(x for x in lab_all(N) if all((x>>(J|K)&1)==(x>>J&1|x>>K&1) for J,K in q))
def cutw(ed,X): return sum(w for u,v,w in ed if (X>>u&1)!=(X>>v&1))
def mins(n,ed,col,N):                                    # col[v] in 0..N or None; brute force: entropy and inclusion-minimal minimum cut of every region
    best={}; 
    for X in range(1<<n):
        J=0; ok=True; seen={}
        for v,c in enumerate(col):
            if c is None: continue
            s=X>>v&1
            if seen.setdefault(c,s)!=s: ok=False; break
        if not ok or seen.get(N,0): continue
        free=[i for i in range(N) if i not in seen]; J=sum(1<<i for i,s in seen.items() if s and i<N); w=cutw(ed,X)
        for r in range(1<<len(free)):
            K=J|sum(1<<free[b] for b in range(len(free)) if r>>b&1)
            if K not in best or w<best[K][0]: best[K]=[w,X]
            elif w==best[K][0]: best[K][1]&=X
    return best
def A(T):
    bad=0; n=0; zero=0
    for t in range(T):
        N=rg.choice((2,3,3,4,4)); m=1<<N
        S=[0]*m
        for _ in range(rg.randint(1,5)):                 # sums of star graphs with small weights, legs may be zero; sometimes not realisable (GHZ added)
            w=[rg.choice((0,0,1,1,2,3)) for _ in range(N+1)]; tot=sum(w)
            for J in range(1,m): a=sum(w[i] for i in range(N) if J>>i&1); S[J]+=min(a,tot-a)
        if rg.random()<.3:
            Q=rg.sample(range(N+1),min(4,N+1))
            for J in range(1,m): a=sum(1 for i in Q if i<N and J>>i&1); S[J]+=0<a<len(Q)
        o=rg.randint(0,N); W=frame(S,N,o); assert W==VC.swapped(S,N,o); zero+=min(S[1:])==0
        try: mine=VC.all_labels(W,N)
        except ValueError: continue
        n+=1; bad+=mine!=lab(W,N)
    print('A label enumeration: vectors',n,'with a zero entropy',zero,'disagreements with brute force',bad,'| sizes',[len(lab_all(k)) for k in (2,3,4,5)],flush=True)
def B(T):
    c=dict(graphs=0,frames=0,zero_entropy=0,label_outside=0,merge_changes=0,subdivision_lowers=0,CJ_not_min=0,edge_not_reduced=0,no_terminal=0)
    for t in range(T):
        N=rg.choice((2,3,3,4)); n=rg.randint(N+1,9); col=[None]*n
        cols=[i for i in range(N+1)]
        if rg.random()<.2: cols.remove(rg.choice(cols)); c['no_terminal']+=1
        for i,cc in enumerate(cols): col[i]=cc
        if n>len(cols)+1 and rg.random()<.4: col[len(cols)]=rg.choice(cols)
        ed=[(u,v,rg.choice((0,0,1,1,2,3))) for u in range(n) for v in range(u) if rg.random()<.45]
        c['graphs']+=1
        for o in range(N+1):
            cl=[None if x is None else (N if x==o else o if x==N else x) for x in col]; b=mins(n,ed,cl,N); S=[b[J][0] for J in range(1<<N)]; c['frames']+=1; c['zero_entropy']+=min(S[1:])==0
            assert S[0]==0; L=lab(S,N); LS=set(L); x=[sum(1<<J for J in range(1,1<<N) if b[J][1]>>v&1) for v in range(n)]; c['label_outside']+=any(z not in LS for z in x)
            tt=[sum(1<<J for J in range(1,1<<N) if J>>i&1) for i in range(N)]+[0]; assert all(x[v]==tt[k] for v,k in enumerate(cl) if k is not None)
            G={}
            for u,v,w in ed:
                if x[u]!=x[v]: k=(min(x[u],x[v]),max(x[u],x[v])); G[k]=G.get(k,0)+w
            def ents(G):
                V=sorted(set(tt)|{p for k in G for p in k}); 
                if len(V)>15: return None
                p={v:i for i,v in enumerate(V)}; cc=[None]*len(V)
                for i,z in enumerate(tt): cc[p[z]]=i
                q=mins(len(V),[(p[a],p[b],w) for (a,b),w in G.items()],cc,N); return [q[J][0] for J in range(1<<N)]
            e=ents(G); c['merge_changes']+=e is not None and e!=S
            todo=list(G.items()); R={}
            while todo:                                  # subdivide through a random label strictly between
                (a,d),w=todo.pop(); mid=[z for z in L if z not in (a,d) and not (a^z)&(z^d)]
                if mid: z=rg.choice(mid); todo+=[((min(a,z),max(a,z)),w),((min(z,d),max(z,d)),w)]
                else: R[(a,d)]=R.get((a,d),0)+w
            e=ents(R); c['subdivision_lowers']+=e is not None and e!=S
            c['CJ_not_min']+=any(sum(w for (a,d),w in R.items() if (a>>J&1)!=(d>>J&1))!=S[J] for J in range(1,1<<N))
    print('B theorem A/B:',c,flush=True)
def tri(c):
    try: return VC.verify(json.loads(json.dumps(c)))
    except Exception as e: return ('crash',type(e).__name__+': '+str(e)[:80])
def C():
    st=lambda w,N: [0]+[min(a,sum(w)-a) for a in (sum(w[i] for i in range(N) if J>>i&1) for J in range(1,1<<N))]
    S=st([1,1,1,1],3); N=3                              # perfect tensor star: realisable by construction
    lb=lambda T: [format(x,'x') for x in VC.all_labels(T,N)]
    T=[-1]+S[1:]; print('C1 empty region entropy -1, alpha on region 0, no cuts:',tri(dict(N=N,target=T,purifier=N,labels=lb(T),alpha={'0':1},cuts=[])))
    K4=[sum(1 for i in range(4) for j in range(i) if (J>>i&1)!=(J>>j&1)) for J in range(8)]; T=[1]+K4[1:]     # complete graph on a,b,c,p: realisable
    print('C2 empty region entropy +1, one cut for region 0:',tri(dict(N=N,target=T,purifier=N,labels=lb(T),alpha={},cuts=[[0,1,'0']])))
    T=S+[-5]; print('C3 one extra entry -5, alpha on region 8:',tri(dict(N=N,target=T,purifier=N,labels=lb(S),alpha={'8':1},cuts=[])))
    X=2**53; ex=st([X,1,1,X+2],3); T=list(ex); T[1]=float(T[1]); assert T==ex; L=VC.all_labels(ex,3); U=sum(1<<i for i,x in enumerate(L) if x>>1&1 or x>>2&1 or x>>4&1)
    print('C4 target equal to a realisable integer vector, one entry written as a float:',ex,tri(dict(N=N,target=T,purifier=N,labels=lb(ex),alpha={'1':1,'2':1,'4':1},cuts=[[7,1,format(U,'x')]])))
    print('   same with integers only:',tri(dict(N=N,target=ex,purifier=N,labels=lb(ex),alpha={'1':1,'2':1,'4':1},cuts=[[7,1,format(U,'x')]])))
    print('C5 SSA-violating target:',tri(dict(N=2,target=[0,1,1,3],purifier=2,labels=[],alpha={},cuts=[])))
    print('C6 wrong length (short):',tri(dict(N=3,target=[0,1,1],purifier=3,labels=[],alpha={},cuts=[])))
def D():
    base={f:json.load(open(os.path.join(H,'method',f'cert_{f}.json'))) for f in ('ghz4','ghz7','row1_minus_bell')}
    for f,c in base.items(): print('D original',f,tri(c)[0], 'purifier',c['purifier'])
    c0=base['ghz4']; N=6; acc=0; n=0; kinds={}
    def star(): 
        w=[rg.choice((0,1,1,2)) for _ in range(N+1)]; return [min(a,sum(w)-a) for a in (sum(w[i] for i in range(N) if J>>i&1) for J in range(1<<N))]
    lab0=c0['labels']
    for t in range(1500):                                # targets realisable by construction (sums of stars and of the certificate's own saturations), certificate mutated
        c=copy.deepcopy(c0); S=[0]*64
        for _ in range(rg.randint(1,3)): S=[a+b for a,b in zip(S,star())]
        c['target']=S
        try: c['labels']=[format(x,'x') for x in VC.all_labels(VC.swapped(S,N,c['purifier']),N,150)]
        except ValueError: continue
        k=rg.randrange(6)
        if k==1: c['cuts']+=[copy.deepcopy(rg.choice(c['cuts']))]
        if k==2: J=rg.choice(list(c['alpha'])); c['alpha'][J]=rg.choice((0,-1,1))
        if k==3: i=rg.randrange(len(c['cuts'])); c['cuts'][i][1]=rg.choice((-1,2,3))
        if k==4: i=rg.randrange(len(c['cuts'])); c['cuts'][i][0]=rg.choice((-1,64,0,rg.randrange(64)))
        if k==5: i=rg.randrange(len(c['cuts'])); c['cuts'][i][2]=format(rg.getrandbits(len(c['labels'])),'x')
        r=tri(c); n+=1; kinds[str(r[1])[:22]]=kinds.get(str(r[1])[:22],0)+1; acc+=r[0] is True
    print('D forgeries on realisable well-formed targets: tried',n,'accepted',acc,'reasons',kinds)
    g=copy.deepcopy(c0); g['labels']=g['labels'][:-1]; print('D label removed',tri(g)); g=copy.deepcopy(c0); g['purifier']=9; print('D purifier 9',tri(g)); g['purifier']=-1; print('D purifier -1',tri(g))
if __name__=='__main__': A(400); B(250); C(); D()
