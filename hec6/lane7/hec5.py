"""HEC_5 facets (8 orbits, literature list) as vectors over subsets of 5 parties 0..4, purifier 5. Control: 372 facets."""
import itertools, numpy as np
P={c:i for i,c in enumerate('ABCDE')}
def par(s):
    v={}
    for t in s.split():
        c=1
        if t[0] in '+-': sg=1 if t[0]=='+' else -1; t=t[1:]
        else: sg=1
        n=''
        while t[0].isdigit(): n+=t[0]; t=t[1:]
        m=sum(1<<P[x] for x in t); v[m]=v.get(m,0)+sg*(int(n) if n else 1)
    return v
REPS=[par(s) for s in ['A B -AB','AB BC AC -A -B -C -ABC','ABC BC ABD CD -A'.replace('ABC BC ABD CD -A','AB BCD ACD -A -B -CD -ABCD'),
 'ABC BCD CDE DEA EAB -AB -BC -CD -DE -EA -ABCDE',
 '2ABC ABD ABE ACD ADE BCE BDE -AB -ABCD -ABCE -ABDE -AC -AD -BC -BE -DE',
 'ABE ABC ABD ACD ACE ADE BCE BDE CDE -AB -ABCE -ABDE -AC -ACDE -AD -BCD -BE -CE -DE',
 'ABC ABD ABE ACD ACE BC DE -AB -ABCD -ABCE -AC -ADE -B -C -D -E',
 '3ABC 3ABD 3ACE ABE ACD ADE BCD BCE BDE CDE -2AB -2ABCD -2ABCE -2AC -2BD -2CE -ABDE -ACDE -AD -BC -DE -AE']]
def facets():
    out={}
    for r,v in enumerate(REPS):
        for pm in itertools.permutations(range(6)):
            w=np.zeros(32,int)
            for m,c in v.items():
                k=sum(1<<pm[i] for i in range(5) if m>>i&1)
                if k&32: k=63^k
                w[k]+=c
            out[tuple(w)]=r
    return out
if __name__=='__main__':
    f=facets(); from collections import Counter; print(len(f),Counter(f.values()))
    rng=np.random.default_rng(0); A=np.array(list(f))
    # validity on random graphs with 6 terminals and n inner vertices
    worst=0;tight=np.zeros(len(A),bool)
    for it in range(3000):
        n=rng.integers(1,5); V=6+n; ed=list(itertools.combinations(range(V),2)); c=rng.integers(0,4,len(ed))*(rng.random(len(ed))<rng.choice([.3,.6]))
        mask=np.arange(1<<V); side=(mask[:,None]>>np.arange(V))&1; cost=sum(c[i]*(side[:,a]^side[:,b]) for i,(a,b) in enumerate(ed))
        S=np.array([min(cost[(mask&63)==X]) for X in range(32)]); x=A@S; worst=min(worst,x.min()); tight|=(x==0)&(S.sum()>0)
    print('min over random graphs',worst,'tight sometimes',tight.sum())
