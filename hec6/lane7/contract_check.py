"""EXACT integers: K = any min AB-cut; every component O of G-K with exactly one terminal tau can be contracted to tau without changing any S(X); no component with positive boundary has 0 terminals;
and S(T)=sum over components of S(terminals in it). usage: seed number"""
import random,sys,itertools
random.seed(int(sys.argv[1])); done=tested=bad=nozero=0; add=0; pure=0; from collections import Counter; parts=Counter()
while done<int(sys.argv[2]):
    t=random.choice([3,4,5]); n=random.randint(2,5); V=2+t+n; W={}
    for a,b in itertools.combinations(range(V),2):
        if random.random()<random.choice([.25,.4]): W[a,b]=random.randint(1,4)
    cost=[0]*(1<<V)
    for (a,b),v in W.items():
        for m in range(1<<V):
            if (m>>a^m>>b)&1: cost[m]+=v
    term=(1<<(2+t))-1; S={}
    for m in range(1<<V):
        k=m&term
        if k not in S or cost[m]<S[k]: S[k]=cost[m]
    if S[1]+S[2]-S[3]<=0: continue                       # g>0 only
    done+=1; Ks=[m for m in range(1<<V) if m&term==3 and cost[m]==S[3]]; K=random.choice(Ks)
    adj=[0]*V
    for a,b in W: adj[a]|=1<<b; adj[b]|=1<<a
    rest=((1<<V)-1)&~K; comps=[]
    while rest:
        c=rest&-rest
        while True:
            d=c
            for v in range(V):
                if c>>v&1: d|=adj[v]&~K
            if d==c: break
            c=d
        comps.append(c); rest&=~c
    allow=[]; sizes=[]
    for c in comps:
        k=bin(c&term).count('1'); bd=sum(v for (a,b),v in W.items() if (c>>a^c>>b)&1)
        if k==0: nozero+=bd>0
        else: sizes.append(k)
        if k==1: allow.append(c)
    if S[term&~3]!=sum(S[c&term] for c in comps if c&term): add+=1
    parts[tuple(sorted(sizes,reverse=True))]+=1
    if not allow: continue
    tested+=1; S2={}
    for m in range(1<<V):
        if all(m&c in (0,c) for c in allow):
            k=m&term
            if k not in S2 or cost[m]<S2[k]: S2[k]=cost[m]
    bad+=S2!=S
print('graphs with g>0',done,'with a one-terminal component',tested,'contraction changes S in',bad,'| components with 0 terminals and positive boundary',nozero,'| S(T) not additive over components',add); print(dict(parts.most_common(12)))
