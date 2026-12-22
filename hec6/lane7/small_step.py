"""EXACT integers. Key step of Theorem E: K = SMALLEST min AB-cut; change weights INSIDE K (up or down, new edges allowed, one new inner vertex h allowed) by a small amount:
S(Y) for all Y in T, and S(AB), do not change. Weights are scaled by SCALE, changes are at most 1 per edge. Control: the same with changes that are not small, and with the LARGEST min cut."""
import random,sys,itertools
random.seed(int(sys.argv[1])); need=int(sys.argv[2]); done=0; bad=0; badbig=0; badlargest=0; nl=0; sepchg=0
def table(W,V):
    cost=[0]*(1<<V)
    for (a,b),v in W.items():
        if v:
            A,B=1<<a,1<<b
            for m in range(1<<V):
                if bool(m&A)!=bool(m&B): cost[m]+=v
    return cost
def ent(cost,V,term):
    S={}
    for m,c in enumerate(cost):
        k=m&term
        if k not in S or c<S[k]: S[k]=c
    return S
SC=400
while done<need:
    t=random.choice([3,4]); n=random.randint(2,5); V=2+t+n+1; h=V-1; term=(1<<(2+t))-1; W={}
    for a,b in itertools.combinations(range(V-1),2):
        p=.75 if (a<2 and b>=2+t) else .3
        if random.random()<p and (a,b)!=(0,1): W[a,b]=SC*random.randint(1,4)
    cost=table(W,V); S=ent(cost,V,term)
    if S[1]+S[2]-S[3]<=0: continue
    Ks=[m for m in range(1<<(V-1)) if m&term==3 and cost[m]==S[3]]; K=min(Ks,key=lambda m:bin(m).count('1')); L=max(Ks,key=lambda m:bin(m).count('1'))
    if any(K&~k for k in Ks): raise SystemExit('smallest cut not unique')
    if bin(K).count('1')<4: continue
    done+=1
    def pert(Kset,amp,withh):
        vs=[v for v in range(V-1) if Kset>>v&1]+([h] if withh else []); U=dict(W)
        for a,b in itertools.combinations(sorted(vs),2):
            if random.random()<.7: U[a,b]=max(0,U.get((a,b),0)+(random.randint(-1,1) if amp==1 else random.randint(-amp,amp)))
        return ent(table(U,V),V,term)
    ns=[k for k in S if (k&1)==(k>>1&1)]
    P=pert(K,1,True); bad+=any(P[k]!=S[k] for k in ns); sepchg+=any(P[k]!=S[k] for k in S if k not in ns)
    P=pert(K,3*SC,True); badbig+=any(P[k]!=S[k] for k in ns)
    if L!=K: nl+=1; P=pert(L,1,False); badlargest+=any(P[k]!=S[k] for k in ns)
print('graphs',done,'| small changes inside the smallest K: non-separating S changed in',bad,'(separating S changed in',sepchg,') | control, large changes:',badbig,'| control, small changes inside the LARGEST min cut:',badlargest,'of',nl)
