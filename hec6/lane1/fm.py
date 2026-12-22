"""Full J-empty problem. T terminals 0..t-1; LHS family X (masks over T) ; nodes (x,l), x in 2^m, l=1 inner(K) 0 outer.
A=(all,1), B=(0,1), terminal k=(x_k,0). LHS cuts: A X_i, AB. Seek c'>=0 on cube edges with c'(AX_i)<=S(AX_i)-g, c'(AB)<=S(AB),
S'(AZ)>=S(AZ)-g, S'(Z)>=S(Z) for all Z subset T."""
import numpy as np, ctypes, highspy
L=ctypes.CDLL('./mc.so')
def cuts(W,term,regs):
    n=len(W); r=len(regs); v=np.zeros(r); sd=np.zeros((r,n),np.int8); W=np.ascontiguousarray(W,np.float64); term=np.array(term,np.int32); regs=np.array(regs,np.int32)
    p=lambda a,t:a.ctypes.data_as(ctypes.POINTER(t))
    L.cuts(n,p(W,ctypes.c_double),len(term),p(term,ctypes.c_int),r,p(regs,ctypes.c_int),p(v,ctypes.c_double),p(sd,ctypes.c_byte)); return v,sd
class Prob:
    def __init__(s,t,X):
        s.t=t; s.X=X; m=len(X); s.m=m; M=1<<m
        s.xt=[sum(1<<i for i in range(m) if X[i]>>k&1) for k in range(t)]
        # allowed inner/outer types: respect nesting
        def ok(x): return all(not(x>>i&1) or (x>>j&1) for i in range(m) for j in range(m) if i!=j and X[i]&X[j]==X[i])
        s.types=[(x,l) for l in (1,0) for x in range(M) if ok(x)]; s.id={ty:i for i,ty in enumerate(s.types)}; s.n=len(s.types)
        s.A=s.id[(M-1,1)]; s.B=s.id[(0,1)]; s.term=[s.A,s.B]+[s.id[(x,0)] for x in s.xt]; s.distinct=len(set(s.term))==t+2
        s.E=[]
        for (x,l),i in s.id.items():
            for b in range(m):
                y=x^(1<<b)
                if x>>b&1 and (y,l) in s.id: s.E.append((i,s.id[(y,l)]))
            if l==1: s.E.append((i,s.id[(x,0)]))
        # nesting may delete cube edges: add all pairs whose geodesic has no allowed interior point
        have={frozenset(e) for e in s.E}
        for (x,l),i in s.id.items():
            for (y,l2),j in s.id.items():
                if i<j and frozenset((i,j)) not in have:
                    if l==l2 and not any(z not in(x,y) and (z|(x&y))==z and (z&(x|y))==z and ok(z) for z in range(M)): s.E.append((i,j))
        s.E=np.array(s.E); full=(1<<t)-1
        s.regs=[]; s.kind=[]
        for Z in range(full+1):
            s.regs.append(1|(Z<<2)); s.kind.append(1)
            if 0<Z: s.regs.append(Z<<2); s.kind.append(0)
        s.kind=np.array(s.kind); s.lab=np.array([[x>>i&1 for i in range(m)]+[l] for x,l in s.types],np.int8)
        s.lhsr=[s.regs.index(1|(X[i]<<2)) for i in range(m)]; s.rAB=s.regs.index(full<<2)
    def W(s,c):
        w=np.zeros((s.n,s.n)); np.add.at(w,(s.E[:,0],s.E[:,1]),c); return w+w.T
    def relabel(s,W,term):
        """arbitrary graph W with terminals term -> type-weights c (subdividing along geodesics)"""
        v,sd=cuts(W,term,s.regs); lab=np.concatenate([sd[s.lhsr],1-sd[[s.rAB]]]).T
        c=np.zeros(len(s.E)); ei={frozenset(e):k for k,e in enumerate(map(tuple,s.E))}; nodes=[]
        for r in lab:
            x=sum(int(r[i])<<i for i in range(s.m)); nodes.append(s.id.get((x,int(r[-1])),-1))
        if min(nodes)<0: return None
        import heapq
        for i in range(len(W)):
            for j in range(i):
                if W[i,j]>0 and nodes[i]!=nodes[j]:
                    a,b=nodes[i],nodes[j]
                    while a!=b:   # step to a neighbour on geodesic (random)
                        da=(s.lab[a]!=s.lab[b]); best=[]
                        for (p,q) in s.adj[a]:
                            d1=(s.lab[p]!=s.lab[a]); d2=(s.lab[p]!=s.lab[b])
                            if d1.sum()+d2.sum()==da.sum(): best.append((p,q))
                        p,q=best[s.rng.integers(len(best))]; c[q]+=W[i,j]; a=p
        return c
    def prep(s,rng):
        s.rng=rng; s.adj=[[] for _ in range(s.n)]
        for k,(a,b) in enumerate(s.E): s.adj[a].append((b,k)); s.adj[b].append((a,k))
    def solve(s,c,tol=1e-6,maxit=120):
        S,sd=cuts(s.W(c),s.term,s.regs); iA=s.regs.index(1); iB=s.regs.index(1|(((1<<s.t)-1)<<2)); g=(S[iA]+S[iB]-S[s.rAB])/2
        if g<=1e-9: return 0,0,None
        T=S-g*s.kind; M=len(s.E); h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
        for e in range(M): h.addVar(0,inf)
        h.addVar(0,inf); h.changeColCost(M,1.0)
        def add(row_lo,row_hi,side,slack):
            idx=np.nonzero(side[s.E[:,0]]!=side[s.E[:,1]])[0].astype(np.int32); co=np.ones(len(idx))
            if slack: idx=np.append(idx,M).astype(np.int32); co=np.ones(len(idx))
            h.addRow(row_lo,row_hi,len(idx),idx,co)
        for i in range(s.m): add(-inf,float(T[s.lhsr[i]]),s.lab[:,i],False)
        add(-inf,float(T[s.rAB]),s.lab[:,-1],False)
        for r in range(len(s.regs)): add(float(T[r]),inf,sd[r],True)
        for it in range(maxit):
            h.run(); x=np.array(h.getSolution().col_value); t=x[M]; v,sd2=cuts(s.W(np.maximum(x[:M],0)),s.term,s.regs); new=0
            for r in range(len(s.regs)):
                if v[r]+t<T[r]-tol*10: add(float(T[r]),inf,sd2[r],True); new+=1
            if not new: break
        return t/g,g,x[:M]
