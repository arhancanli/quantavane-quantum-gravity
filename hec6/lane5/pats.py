"""Published seven-party facets: separating regions, label lattice sizes."""
import sys,itertools; sys.path.insert(0,__import__('os').environ['QG_ROOT']+'/lcc'); from lcc_test import parse,bell,P
def ideals(X):                      # monotone labels: bit i <= bit j when X_i subset X_j
    m=len(X); up=[sum(1<<j for j in range(m) if X[i]&X[j]==X[i]) for i in range(m)]; L={0}; fr=[0]
    while fr:
        nx=[]
        for l in fr:
            for i in range(m):
                q=l|up[i]
                if q not in L: L.add(q); nx.append(q)
        fr=nx
    return sorted(L)
if __name__=='__main__':
    tex=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex').read(); tex=tex[tex.index('label{app:facet-examples}'):]
    for i,q in enumerate(parse(tex)):
        prs=[(x,y,bell(q,x,y)) for x,y in itertools.combinations(P,2) if bell(q,x,y)]; a,b,_=prs[0]; T=[p for p in P if p not in(a,b)]
        pos=[];neg=[];oth=[0,0]
        for J,c in q.items():
            if (a in J)!=(b in J):
                if b in J: J=frozenset(P)-J
                X=sum(1<<T.index(p) for p in J if p in T); (pos if c>0 else neg).append((X,c))
            else: oth[c<0]+=1
        ab=q.get(frozenset(a+b),0)+q.get(frozenset(P)-frozenset(a+b),0)
        print(i,'bell',prs,'T',''.join(T),'pos',[(format(x,'06b'),c) for x,c in pos],'neg',len(neg),[(format(x,'06b'),c) for x,c in neg],'AB coef',ab,'other pos/neg',oth,'ideals',len(ideals([x for x,_ in pos])))
