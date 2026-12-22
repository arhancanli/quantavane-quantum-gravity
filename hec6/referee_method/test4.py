"""Hostile referee, part 2: four parties, where the cone is known (10 subadditivity + 10 monogamy facets under S5). Own vectors, own cone test, own flow.
Runs hec6/colgen2.py on vectors just outside and just inside; every outside vector also goes through make_cert.certify -> JSON -> verify_cert.verify,
and through my own second check of the certificate. argv: seed, per-class count, time limit. One process; waits while load >= 60; stops above 450 MB."""
import sys, os, json, random, itertools, time, resource, subprocess
H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0]=[H,os.path.join(H,'method'),os.path.dirname(os.path.abspath(__file__))]
import verify_cert as VC, make_cert as MC, colgen2; from colgen2 import CG; from attack import frame, lab
_price=CG.price
def price(s,Z,dl):                                       # count the rounds in which no unused label helps although all of them were priced
    P=_price(s,Z,dl); s.empty=getattr(s,'empty',0)+(not P and bool(s.act) and len(Z)+len(s.V)==len(s.Ty) and time.time()<dl); return P
CG.price=price
g2={'__name__':'nopruning'}; src=open(os.path.join(H,'colgen2.py')).read(); assert src.count('if len(s.V)>45:')==1; exec(compile(src.replace('if len(s.V)>45:','if len(s.V)>10**9:'),'colgen2_nopruning','exec'),g2)
seed,per,TL=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); rg=random.Random(seed); N=4; F=15; P5=range(5)
def ent(S,X): X=set(X); X=X if 4 not in X else set(P5)-X; return S[sum(1<<i for i in X)] if X else 0
SA=[(i,j) for i in P5 for j in range(i)]; MMI=[]
for pr in itertools.combinations(P5,2): r=[{i} for i in P5 if i not in pr]; MMI.append((r[0],r[1],r[2]))           # partition {pr},{x},{y},{z}: I3 of any three of the four parts is the same facet
def fsa(S,f): i,j=f; return ent(S,{i})+ent(S,{j})-ent(S,{i,j})
def fm(S,f): A,B,C=f; return ent(S,A|B)+ent(S,B|C)+ent(S,A|C)-ent(S,A)-ent(S,B)-ent(S,C)-ent(S,A|B|C)
def viol(S): return [k for k,f in enumerate(SA) if fsa(S,f)<0],[k for k,f in enumerate(MMI) if fm(S,f)<0]
def star(w): t=sum(w); return [0]+[min(a,t-a) for a in (sum(w[i] for i in range(4) if J>>i&1) for J in range(1,16))]
RAYS=[star([1 if i in p else 0 for i in P5]) for p in itertools.combinations(P5,2)]+[star([0 if i==k else 1 for i in P5]) for k in P5]+[star([2 if i==k else 1 for i in P5]) for k in P5]
GHZ=[[0]+[int(0<len(q&{i for i in range(4) if J>>i&1})<len(q)) for J in range(1,16)] for r in (4,5) for q in map(set,itertools.combinations(P5,r))]
add=lambda *v: [sum(x) for x in zip(*v)]; mul=lambda k,v: [k*x for x in v]
def comb(rays,k,lo,hi):
    S=[0]*16
    for r in rg.sample(rays,min(k,len(rays))): S=add(S,mul(rg.randint(lo,hi),r))
    return S
def relabel(S):
    p=list(P5); rg.shuffle(p); return [0]+[ent(S,{p[i] for i in range(4) if J>>i&1}) for J in range(1,16)]
def make(cl):
    for _ in range(5000):
        f=rg.choice(MMI); on=[r for r in RAYS if fm(r,f)==0]; off=[r for r in RAYS if fm(r,f)>0]; r=rg.choice(off)
        if cl=='out_near': S=add(mul(rg.choice((2,5,20)),comb(on,len(on),1,3)),mul(-1,r))                                     # just across one monogamy facet, otherwise generic
        elif cl=='out_mid': S=add(mul(rg.choice((2,4,10)),comb(on,rg.randint(4,9),1,3)),mul(-1,r))                             # across the facet at a lower dimensional face
        elif cl=='out_sparse': S=add(comb(RAYS,rg.randint(0,3),1,3),rg.choice(GHZ))                                            # many saturations, often zero mutual informations
        elif cl=='out_zero':                                                                                                  # a party (or the purifier) with entropy 0
            k=rg.choice(P5); R0=[x for x in RAYS if ent(x,{k})==0]; S=add(comb(R0,rg.randint(0,4),1,3),star([0]*5),[g for g in GHZ if ent(g,{k})==0][0])
        elif cl=='out_sa': i=rg.choice(SA); o1=[x for x in RAYS if fsa(x,i)==0]; o2=[x for x in RAYS if fsa(x,i)>0]; S=add(mul(rg.choice((3,10)),comb(o1,len(o1),1,2)),mul(-1,rg.choice(o2)))
        elif cl=='in_near': S=add(mul(rg.choice((2,5,20)),comb(on,len(on),1,3)),r)
        elif cl=='in_facet': S=comb(on,rg.randint(4,len(on)),1,3)
        elif cl=='in_sparse': S=comb(RAYS,rg.randint(1,4),1,4)
        elif cl=='in_zero': k=rg.choice(P5); S=comb([x for x in RAYS if ent(x,{k})==0],rg.randint(1,5),1,3)
        a,b=viol(S)
        if min(S)<0: continue
        if cl.startswith('in') and not a and not b: return relabel(S)
        if cl=='out_sa' and a: return relabel(S)
        if cl in('out_near','out_mid','out_sparse','out_zero') and b and not a: return relabel(S)
    return None
def flow(n,C,s,t):                                       # own integer augmenting-path max-flow on a dense matrix
    C=[r[:] for r in C]; f=0
    while True:
        par={s:None}; q=[s]
        for u in q:
            if t in par: break
            for v in range(n):
                if C[u][v]>0 and v not in par: par[v]=u; q.append(v)
        if t not in par: return f
        v=t; b=10**18
        while par[v] is not None: b=min(b,C[par[v]][v]); v=par[v]
        v=t
        while par[v] is not None: u=par[v]; C[u][v]-=b; C[v][u]+=b; v=u
        f+=b
def graph_ok(S,sol):                                     # exact if some denominator works, else largest entropy error of the float graph
    W=[int(x) for x in sol['S']]
    if not any(frame(S,4,o)==W for o in P5): return 'WRONG TARGET',None
    T=sol['T']; n=len(T); w=[float(x) for x in sol['w']]; tt=[sum(1<<J for J in range(1,16) if J>>i&1) for i in range(4)]+[0]
    if [T[i] for i in sol['tid']]!=tt: return 'WRONG TERMINALS',None
    def errs(D):
        C=[[0]*(n+2) for _ in range(n+2)]; big=10**12*(D if D<10**4 else 1)
        for (i,j),x in zip(sol['E'],w): z=round(x*D); C[i][j]+=z; C[j][i]+=z
        m=0
        for J in range(1,16):
            K=[r[:] for r in C]
            for i in P5: 
                if i<4 and J>>i&1: K[n][sol['tid'][i]]=big
                else: K[sol['tid'][i]][n+1]=big
            m=max(m,abs(flow(n+2,K,n,n+1)-D*W[J])/D)
        return m
    for D in (1,2,3,4,6,12,24,60):
        if all(abs(x*D-round(x*D))<5e-3 for x in w) and errs(D)==0: return 'exact',D
    return 'float',errs(10**6)
def second(c):                                           # own check of the certificate: target sane, own labels, contraction via packed columns, evaluation on cone rays
    N,T=c['N'],c['target']; assert N==4 and len(T)==16 and T[0]==0 and all(type(x) is int and x>=0 for x in T) and c['purifier'] in P5
    W=frame(T,4,c['purifier']); L=lab(W,4); assert [format(x,'x') for x in L]==c['labels']; n=len(L)
    a={int(j):v for j,v in c['alpha'].items()}; assert all(1<=j<16 and type(v) is int and v>=0 for j,v in a.items())
    for J,b,U in c['cuts']:
        U=int(U,16); assert 1<=J<16 and type(b) is int and b>=0 and 0<=U<1<<n
        for i,x in enumerate(L):
            for k in range(5):
                if x==(sum(1<<j for j in range(1,16) if j>>k&1) if k<4 else 0): assert (U>>i&1)==(J>>k&1 if k<4 else 0)
    for i in range(n):
        for k in range(i):
            if sum(b for J,b,U in c['cuts'] if (int(U,16)>>i^int(U,16)>>k)&1)>sum(v for j,v in a.items() if (L[i]^L[k])>>j&1): return False
    e=lambda S: sum(v*S[j] for j,v in a.items())-sum(b*S[J] for J,b,_ in c['cuts'])
    assert e(W)<0; q=[(J,K) for J in range(1,16) for K in range(J+1,16) if J&K not in (J,K) and W[J]+W[K]==W[J|K]+W[J&K]]; q0=[(J,K) for J in range(1,16) for K in range(J+1,16) if J&K not in (J,K) and T[J]+T[K]==T[J|K]+T[J&K]]
    neg=on=wrong=0
    for r in RAYS:
        x=frame(r,4,c['purifier']); f=all(x[J]+x[K]==x[J|K]+x[J&K] for J,K in q); g=all(r[J]+r[K]==r[J|K]+r[J&K] for J,K in q0)
        if e(x)<0: neg+=1; on+=f; wrong+=g               # wrong: target-frame saturations hold but the certificate inequality fails
    return dict(rays_neg=neg,rays_neg_on_face=on,rays_neg_on_target_frame_face=wrong)
if __name__=='__main__':
    print('START',time.strftime('%F %T'),'seed',seed,'per class',per,'limit',TL,'| rays inside cone',all(viol(r)==([],[]) for r in RAYS),'| GHZ violates only monogamy',all(viol(g)[0]==[] and viol(g)[1] for g in GHZ),flush=True)
    tot={}; seen=set(); certs=[]; LOGC=os.path.join(os.path.dirname(os.path.abspath(__file__)),f'certs4_{seed}.jsonl'); open(LOGC,'w').close()
    for i in range(per):
        for cl in ('out_near','in_near','out_mid','in_facet','out_sparse','in_sparse','out_zero','in_zero','out_sa'):
            while os.getloadavg()[0]>=60: time.sleep(20)
            S=make(cl)
            if S is None or tuple(S) in seen: continue
            seen.add(tuple(S)); r=dict(cl=cl,S=S,viol=viol(S)); t=time.time()
            try: g=CG(S,4); d=g.run(TL)
            except TypeError as ex: g=None; d=dict(status='CRASH' if any(min([W[J]+W[K]-W[J|K]-W[J&K] for J in range(1,16) for K in range(1,16)])<0 for W in [frame(S,4,o) for o in P5]) else 'CRASH?')     # CRASH = strong subadditivity violated
            r['colgen2']=d['status']; r['rounds']=d.get('rounds'); r['labels']=len(g.Ty) if g else None; r['no_label_helps']=getattr(g,'empty',0); r['sec']=round(time.time()-t,1)
            if d['status']=='realisable': r['graph']=graph_ok(S,d['sol'])
            if d['status']=='timeout': t=time.time(); d2=g2['colgen2'](S,4,TL); r['colgen2_nopruning']=d2['status']; r['sec2']=round(time.time()-t,1)
            if cl.startswith('out') or i<4:
                c=MC.certify(S,4,tlimit=TL); r['certify']=c['status']
                if c['status']=='realisable': r['certify_graph']=graph_ok(S,c['sol'])
                if c.get('cert'): j=json.loads(json.dumps(c['cert'])); v=VC.verify(j); r['cert_valid']=v[0] and j['target']==S; r['purifier']=j['purifier']; r['violation']=c['violation']; r['second']=second(j); certs.append(j); open(LOGC,'a').write(json.dumps(j)+'\n')
            print('ROW',json.dumps(r),flush=True); k=(cl,r['colgen2'],r.get('certify'),r.get('colgen2_nopruning'),r.get('cert_valid'),(r.get('graph') or [None])[0]); tot[k]=tot.get(k,0)+1
            if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>450*2**20: print('RESULT stopped: memory',flush=True); sys.exit()
    acc=inn=n=0                                          # reuse every certificate on nearby targets with the label list recomputed when it has the same length
    for c in certs:
        for _ in range(8):
            T=add(mul(rg.choice((1,2)),c['target']),mul(rg.choice((0,1,1,2,5)),rg.choice(RAYS)),mul(rg.choice((0,0,1)),rg.choice(RAYS)))
            try: L=[format(x,'x') for x in VC.all_labels(VC.swapped(T,4,c['purifier']),4)]; v=VC.verify(dict(c,target=T,labels=L)) if len(L)==len(c['labels']) else (False,)
            except ValueError: continue
            n+=1; inside=viol(T)==([],[]); acc+=v[0]; inn+=v[0] and inside
    print('RESULT certificates reused on other targets',n,'accepted',acc,'accepted although inside the cone',inn,flush=True)
    for k,v in sorted(tot.items(),key=str): print('RESULT',k,v,flush=True)
    print('DONE',time.strftime('%F %T'),flush=True)
