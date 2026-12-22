"""Light-cone (majorisation) test of Grimaldi-Headrick-Hubeny on the published non-superbalanced seven-party facets (2611.21726 B.3).
Centre X, outer region O: keep terms (written without O) containing X. If b_XO=0 and the reduction is balanced in every Y, vacuum
light-cone configurations saturate and NEC-respecting perturbations are safe iff, for all sizes y>=0, the > side list is majorised by the
< side list. If not balanced, the leading term is (1/2) sum_Y b * I >= 0 and UV divergent, so no saturation: reported as 'divergent'."""
import re,itertools,json,sys; import numpy as np
P='ABCDEFGO'
def parse(tex):
    out=[]
    for m in re.finditer(r'\\begin\{aligned\}(.*?)\\end\{aligned\}',tex,re.S):
        s=re.sub(r'\\\\|&|\s','',m.group(1)).rstrip('.').replace(r'\geq','>='); s=re.sub(r'(\d+)\(([^()]*)\)',lambda g:'+'.join(g.group(1)+x for x in g.group(2).split('+')),s); l,r=s.split('>=')
        f=lambda z:{frozenset(t[1]+t[2]):int(t[0] or 1) for t in re.findall(r'(\d*)S_(?:\{([A-Z]+)\}|([A-Z]))',z)}
        n=lambda z:z.count('S_'); L,R=f(l),f(r); assert len(L)==n(l) and len(R)==n(r),(len(L),n(l),len(R),n(r)); assert not re.sub(r'(\d*)S_(?:\{([A-Z]+)\}|([A-Z]))|\+','',l+r).strip(),re.sub(r'(\d*)S_(?:\{([A-Z]+)\}|([A-Z]))|\+','',l+r); q=dict(L)
        for k,v in R.items(): q[k]=q.get(k,0)-v
        out.append(q)
    return out
def bell(q,X,Y): return sum(c for J,c in q.items() if (X in J)!=(Y in J))
def test(q,parties,X,O,rng,trials=4000):
    red={}
    for J,c in q.items():
        K=J if O not in J else frozenset(parties)-J
        if X in K: red[K-{X}]=red.get(K-{X},0)+c
    ot=[p for p in parties if p not in(X,O)]
    if sum(red.values())!=0 or any(sum(c for K,c in red.items() if y in K) for y in ot): return 'divergent',None
    A=np.array([[y in K for y in ot] for K in red],float); c=np.array(list(red.values()))
    if not len(c) or not c.any(): return 'pass',None
    L=np.repeat(np.arange(len(c)),np.maximum(c,0)); R=np.repeat(np.arange(len(c)),np.maximum(-c,0)); assert len(L)==len(R)
    ys=np.concatenate([rng.random((trials,len(ot))),rng.integers(0,4,(trials,len(ot))),rng.exponential(1,(trials,len(ot)))**3,np.array(list(itertools.product((0,1),repeat=len(ot))),float)])
    V=ys@A.T; r=(-np.sort(-V[:,R],1)).cumsum(1); l=(-np.sort(-V[:,L],1)).cumsum(1)
    d=(r-l).min(1)/(1+V.max(1)); i=int(d.argmin()); return ('pass',None) if d[i]>-1e-9 else ('FAIL',(float(d[i]),dict(zip(ot,ys[i].round(3).tolist()))))
if __name__=='__main__':
    rng=np.random.default_rng(1); tex=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex').read(); tex=tex[tex.index('label{app:facet-examples}'):]
    F=parse(tex); print('facets parsed',len(F),'terms',[len(q) for q in F])
    for i,q in enumerate(F):
        b={X+Y:bell(q,X,Y) for X,Y in itertools.combinations(P,2)}; res={}
        for X,O in itertools.permutations(P,2): s,w=test(q,P,X,O,rng); res.setdefault(s,[]).append((X+O,w))
        print('facet',i,'nonzero Bell values',{k:v for k,v in b.items() if v},{k:len(v) for k,v in res.items()},'fails',res.get('FAIL',[])[:3],flush=True)
    # controls: six-party catalogue facets must pass, their negatives must fail
    rows=json.load(open('hec6/data/facets_n6.json')); sub=[frozenset(c) for k in range(1,7) for c in itertools.combinations('ABCDEF',k)]; idx=rng.choice(len(rows),25,replace=False); ok=bad=neg=tot=0
    for j in idx:
        q={s:c for s,c in zip(sub,rows[j]) if c}; X,O=rng.choice(list('ABCDEFO'),2,replace=False); s,_=test(q,'ABCDEFO',X,O,rng,1000); ok+=s=='pass'; bad+=s!='pass'
        s,_=test({k:-v for k,v in q.items()},'ABCDEFO',X,O,rng,1000); neg+=s=='FAIL'; tot+=1
    print('controls: catalogue facets pass',ok,'of',tot,'other',bad,'| negated facets fail',neg,'of',tot)
