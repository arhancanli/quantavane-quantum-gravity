"""Supply-demand rule (HAND). Labels = 4-bit. Two independent halves: (singles,pairs) and its mirror (triples,pairs); plus direct single<triple.
Demand edges (x<y) between comparable TERMINALS with no terminal label strictly between; each demand is served by 'remove at x' or 'add at y'.
A NONTERMINAL single below three terminal pairs (or triple above three) needs 2 of the 3 pair units. Two lower x two upper terminals sharing the
middle label (4-cycle) pass through it: counted as a star with hub = the middle label, hub absorbs one unit... kept simple: such 4-cycles need 2 units less."""
import itertools,sys; from classes import *
pc=lambda x:bin(x).count('1')
def feasible(T):
    T=set(T)-{0,15}
    for flip in (0,15):                 # half: supplies 'add at pair', 'remove at single'; mirror half through complement
        U={x^flip for x in T}; pr=[x for x in U if pc(x)==2]; sg=[x for x in U if pc(x)==1]; ok=False
        dem=[]                          # list of (options per demand)
        for i in (1,2,4,8):
            q=[p for p in pr if p&i]
            if i in U: dem.append(('all',[(('r',i),('a',p)) for p in q]))
            elif len(q)==3: dem.append(('two',q))
        # brute force
        def rec(k,used):
            if k==len(dem): return True
            typ,d=dem[k]
            if typ=='two':
                return any(a not in used and b not in used and rec(k+1,used|{a,b}) for a,b in itertools.combinations([('a',p) for p in d],2))
            def sub(j,u):
                if j==len(d): return rec(k+1,u)
                return any(o not in u and sub(j+1,u|{o}) for o in d[j])
            return sub(0,used)
        if not rec(0,frozenset()): return False
    return True
if __name__=='__main__':
    nm=lambda L:' '.join(format(x,'04b') for x in L); bad={}; mins=[]
    for t in range(1,11):
        C=sorted({canon(L) for L in itertools.combinations(range(1,15),t)}); b=[L for L in C if not feasible(L)]; bad[t]=b
        m=[L for L in b if all(feasible([x for x in L if x!=v]) for v in L)]; mins+=m; print(t,'classes',len(C),'rule says failing',len(b),'minimal',[nm(x) for x in m][:6],flush=True)
