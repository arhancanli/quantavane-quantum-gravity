import re,itertools
s=open(__import__('os').environ['QG_ROOT']+'/external/lit/2611.21726.txt').read()
i=s.index('B.3 Non-superbalanced facets\nFor each'); s=s[i:]
bl=re.findall(r'aligned\}(.*?)\\end\{aligned\}',s,re.S)
P='ABCDEFGO'
def side(t):
    d={}
    t=re.sub(r'(\d+)\s*\(([^)]*)\)',lambda m:'+'.join(m.group(1)+'*'+x for x in m.group(2).split('+')),t)
    for a,b,X in re.findall(r'(\d*)\*?(\d*)S_\{([A-Z]+)\}',t.replace('*S','S')):
        pass
    for m in re.finditer(r'(?:(\d+)\*)?(\d*)\s*S_\{([A-Z]+)\}',t):
        c=int(m.group(1) or 1)*int(m.group(2) or 1); X=frozenset(m.group(3)); d[X]=d.get(X,0)+c
    return d
for n,b in enumerate(bl):
    if '\\geq' not in b: continue
    L,R=[side(re.sub(r'\\displaystyle|\\\\|&|\n|\{\}','',x).replace('S_{','S_{')) for x in b.split('\\geq',1)]
    L={k:v for k,v in L.items()};R=dict(R)
    # single-letter subscripts S_{C} covered by regex
    bell=lambda x,y:sum(v for k,v in L.items() if (x in k)!=(y in k))-sum(v for k,v in R.items() if (x in k)!=(y in k))
    nz=[(x+y,bell(x,y)) for x,y in itertools.combinations(P,2) if bell(x,y)]
    def norm(X): X=set(X); return frozenset(X-{'A'}) if 'A' in X else frozenset(set(P)-X-{'A'})
    ps={norm(k) for k in L if ('A' in k)!=('B' in k)}; ns={norm(k) for k in R if ('A' in k)!=('B' in k)}
    inc=sum(1 for x,y in itertools.combinations(ns,2) if not(x<=y or y<=x))
    print(n,'terms',len(L),len(R),'nonzero Bell',nz,'pos sep',len(ps),'neg sep',len(ns),'incomparable neg pairs',inc)
