# Lemma S on random graphs, exact integers. Usage: lems.py trials seed
import sys,random,numpy as np
from cuts import *
T0=int(sys.argv[1]); R=random.Random(int(sys.argv[2])); Q=1000   # Q = small-step unit denominator
def rnd(t,k,o):
    n=2+t+k+o; w={}
    KK=[0,1]+list(range(t+2,t+2+k)); O=list(range(2,t+2))+list(range(t+2+k,n))
    for a in range(len(KK)):
        for b in range(a+1,len(KK)):
            if R.random()<.75: w[KK[a],KK[b]]=R.randint(1,5)
    for x in KK:
        for y in O:
            if R.random()<.35: w[min(x,y),max(x,y)]=R.randint(1,2)
    for a in range(len(O)):
        for b in range(a+1,len(O)):
            if R.random()<.3: w[O[a],O[b]]=R.randint(1,3)
    return n,w
res=dict(graphs=0,small_ok=0,small_bad=0,upbig_ok=0,upbig_bad=0,sepchg=0,nf_ok=0,nf_bad=0,nfS_ok=0,nfS_bad=0,big_bad=0,big=0,larg=0,larg_bad=0,zraised=0)
def members(M,n): return [v for v in range(n) if M>>v&1]
def nonsep(t): return [r for r in range(4,1<<(t+2),4)]+[3]
def change(w,Kv,n,down,up,newv,sub):
    """change weights inside Kv: down/up ranges in 1/Q units; newv new vertices; sub = subdivide some edges"""
    w2={e:x*Q for e,x in w.items()}; nn=n
    for a in Kv:
        for b in Kv:
            if a<b:
                x=w2.get((a,b),0); w2[a,b]=max(0,x+R.randint(-down,up))
    if sub:
        for (a,b) in [e for e in w if e[0] in Kv and e[1] in Kv][:sub]:
            x=w2[a,b]; w2[a,b]=0; w2[a,nn]=max(0,x-R.randint(0,down)); w2[b,nn]=max(0,x-R.randint(0,down)); nn+=1
    for _ in range(newv):
        for a in Kv+list(range(n,nn)):
            if R.random()<.7: w2[a,nn]=R.randint(0,max(up,1))
        nn+=1
    return nn,w2
while res['graphs']<T0:
    t=R.choice([3,4,5]); k=R.choice([2,3,4]); o=R.choice([0,1]); n,w=rnd(t,k,o)
    if n>11: continue
    co=costs(n,w); S=ent(n,t,co); g2=S[1]+S[2]-S[3]
    L=argcuts(n,t,co,3); K=smallest(L); KL=largest(L); Kv=members(K,n)
    if g2<=0 or len(Kv)<4: continue
    res['graphs']+=1; ns=nonsep(t); E=len(Kv)*(len(Kv)-1)//2+3
    D=(Q-1)//(2*E)          # total loss on any cut < 1 unit = the integer margin c(M,K-M)-w(M) >= 1
    def test(Kv,down,up,newv,sub):
        nn,w2=change(w,Kv,n,down,up,newv,sub); S2=ent(nn,t,costs(nn,w2))
        return all(S2[r]==Q*S[r] for r in ns), any(S2[r]!=Q*S[r] for r in range(len(S)) if r%4 in(1,2))
    ok,ch=test(Kv,D,D,R.choice([0,1,2]),R.choice([0,1,2])); res['small_ok' if ok else 'small_bad']+=1; res['sepchg']+=ch
    ok,_=test(Kv,D,5*Q,R.choice([0,1]),0); res['upbig_ok' if ok else 'upbig_bad']+=1
    ok,_=test(Kv,4*Q,0,0,0); res['big']+=1; res['big_bad']+=not ok
    if KL!=K:
        res['larg']+=1; res['larg_bad']+=not test(members(KL,n),D,0,0,0)[0]
    # normal form: labels from a random list P (contains A and AT), contract, then (variant) lay edges along cube paths
    full=(1<<(t+2))-4
    P=[1,1|full]+[1|4*R.randrange(1<<t) for _ in range(R.choice([1,2]))]
    U=[R.choice(argcuts(n,t,co,r)) for r in P]; m=len(P)
    lab={v:tuple(u>>v&1 for u in U) for v in Kv}; assert set(lab[0])=={1} and set(lab[1])=={0}
    outv=[v for v in range(n) if v not in Kv]
    for variant in (0,1):
        ids={}; 
        for v in range(t+2): ids[('o',v) if v>1 else lab[v]]=v
        nn=t+2
        def gid(key):
            global nn
            if key not in ids: ids[key]=nn; nn+=1
            return ids[key]
        for v in Kv: gid(lab[v])
        for v in outv: gid(('o',v))
        old=nn; w2={}
        def add(a,b,x):
            if a!=b: w2[min(a,b),max(a,b)]=w2.get((min(a,b),max(a,b)),0)+x
        for (a,b),x in w.items():
            ka=lab[a] if a in lab else ('o',a); kb=lab[b] if b in lab else ('o',b)
            if variant==0 or not(a in lab and b in lab): add(gid(ka),gid(kb),x)
            else:
                cur=ka; d=[i for i in range(m) if ka[i]!=kb[i]]; R.shuffle(d)
                for i in d:
                    nx=cur[:i]+(1-cur[i],)+cur[i+1:]; add(gid(cur),gid(nx),x); cur=nx
        if nn>12: continue
        co2=costs(nn,w2); S2=ent(nn,t,co2); K2=smallest(argcuts(nn,t,co2,3))
        img=0
        for v in range(nn):
            if any(ids.get(q)==v for q in ids if q[0]!='o'): img|=1<<v     # all labels, old and new
        good=(K2==img) and all(S2[r]==S[r] for r in ns+P) and all(S2[r]>=S[r] for r in range(len(S)))
        res['nf_ok' if good else 'nf_bad']+=1; res['zraised']+=any(S2[r]>S[r] for r in range(len(S)))
        # Lemma S again in the normal form
        Kv2=members(K2,nn); E2=len(Kv2)**2//2+3; D2=(Q-1)//(2*E2); w3={e:x*Q for e,x in w2.items()}
        for a in Kv2:
            for b in Kv2:
                if a<b: w3[a,b]=max(0,w3.get((a,b),0)+R.randint(-D2,D2))
        S3=ent(nn,t,costs(nn,w3)); good=all(S3[r]==Q*S[r] for r in ns); res['nfS_ok' if good else 'nfS_bad']+=1
print('RESULT',res)
