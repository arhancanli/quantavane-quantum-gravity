"""QG3 lane 1, program 1: EXACT light-cone test over all sizes, for every unordered pair {c,o} (centre, outer region).
For y>=0, 0<=s<=Y=sum(y) the star graph with weights c:Y-s, o:s, i:y_i has S(cT)=Y-|y(T)-s|, S(T)=y(T) (T avoids c,o), so
  Q(star) = b_co(Y-s) + sum_i b_io y_i - 2 sum_T q_T (y(T)-s)_+ ,   q_T = coefficient of cT.
Q(star)>=0 for all (y,s) <=> for every up-closed set K of positive terms the LP below has minimum 0; its dual (lam,nu) is a finite
rational certificate, checked here in exact arithmetic and again by verify_lcc.py. If b_c.=b_o.=0 this IS the majorisation test."""
import sys,json,itertools,time,re; from fractions import Fraction as Fr
import numpy as np; from scipy.optimize import linprog
sys.path.insert(0,'..'); from lcc_test import parse
TEX=__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex'
def bell(q,X,Y): return sum(v for J,v in q.items() if (X in J)!=(Y in J))
def red(q,P,c,o):
    r={}
    for J,v in q.items():
        K=J if o not in J else frozenset(P)-J
        if c in K: r[K-{c}]=r.get(K-{c},0)+v
    return {k:v for k,v in r.items() if v}
def upsets(pos):
    n=len(pos); up=[sum(1<<j for j in range(n) if pos[i]<pos[j]) for i in range(n)]
    order=sorted(range(n),key=lambda i:-len(pos[i])); out=[0]
    for i in order: out+=[K|1<<i for K in out if K&up[i]==up[i]]
    return out
def test(q,P,c,o):
    ot=[p for p in P if p not in(c,o)]; r=red(q,P,c,o); pos=[k for k in r if r[k]>0]; neg=[k for k in r if r[k]<0]
    bco=bell(q,c,o); bi=[bell(q,o,i) for i in ot]; n=len(ot); m=len(neg); certs=[]; ups=upsets(pos)
    A=np.zeros((m+2,n+1+m)); 
    for a,Y in enumerate(neg): A[a,:n]=[i in Y for i in ot]; A[a,n]=-1; A[a,n+1+a]=-1
    A[m,:n]=-1; A[m,n]=1; A[m+1,:n]=1; b=np.zeros(m+2); b[m+1]=1
    for K in ups:
        S=[pos[j] for j in range(len(pos)) if K>>j&1]; qK=sum(r[k] for k in S)
        cy=[bco+bi[a]-2*sum(r[k] for k in S if ot[a] in k) for a in range(n)]; cs=2*qK-bco
        R=linprog(np.array(cy+[cs]+[-2*r[Y] for Y in neg],float),A_ub=A,b_ub=b,method='highs')
        if R.fun<-1e-7:
            y=[Fr(x).limit_denominator(5000) for x in R.x[:n]]; s=Fr(R.x[n]).limit_denominator(5000); Y=sum(y)
            val=bco*(Y-s)+sum(u*v for u,v in zip(bi,y))-2*sum(r[k]*max(sum(y[a] for a in range(n) if ot[a] in k)-s,0) for k in r)
            return 'FAIL' if val<0 else 'CHECK',(str(val),{**{ot[a]:str(y[a]) for a in range(n)},c:str(Y-s),o:str(s)}),len(ups)
        ok=False
        for D in (1,2,3,4,6,12,60,5040):
            lam=[Fr(round(-x*D),D) for x in R.ineqlin.marginals[:m+1]]; nu=lam.pop()
            ok=nu>=0 and all(0<=l<=-2*r[Y] for l,Y in zip(lam,neg)) and cs-sum(lam)+nu>=0 and all(cy[a]+sum(l for l,Y in zip(lam,neg) if ot[a] in Y)-nu>=0 for a in range(n))
            if ok: break
        if not ok: return 'CHECK',('no exact dual',K),len(ups)
        certs.append(([''.join(sorted(k)) for k in S],{''.join(sorted(Y)):str(l) for l,Y in zip(lam,neg) if l},str(nu)))
    return 'pass',certs,len(ups)
def run(name,q,P,out=None,pairs=None):
    t=time.time(); res={}; bad=[]; k=0
    for c,o in pairs or itertools.combinations(P,2):
        v,w,u=test(q,P,c,o); res.setdefault(v,[]).append(c+o); k+=u
        if v!='pass': bad.append((c+o,w))
        elif out is not None: out.append(dict(name=name,c=c,o=o,certs=w))
    print(name,{v:(len(x) if v=='pass' else ' '.join(x)) for v,x in res.items()},'subsets',k,'first witness',bad[:1],round(time.time()-t,1),'s',flush=True); return res
def ineq(L,R,P=None):
    q={}
    for z,sg in((L,1),(R,-1)):
        for t in z.split(): q[frozenset(t)]=q.get(frozenset(t),0)+sg
    return q
if __name__=='__main__':
    print('START',time.ctime(),flush=True); tex=open(TEX).read(); F=parse(tex[tex.index('label{app:facet-examples}'):]); P='ABCDEFGO'; cert=[]
    json.dump([{''.join(sorted(k)):v for k,v in q.items()} for q in F],open('facets7.json','w'))
    sg=ineq('A B','AB')
    # controls first: published statements that must come out right
    e78=ineq('13 156 235 246 356 456 1245 1345','1 2 3 35 46 56 145 1356 2456 12345'); run('CONTROL (78) of 2601.09987: not an HEI but passes all 21',e78,'1234567')
    e53=ineq('123 123 124 125 135 135 234 235','12 13 15 23 24 35 1234 1235 1235'); run('CONTROL (53): not an HEI; pairs with purifier 6 pass, some other pair fails',e53,'123456')
    run('CONTROL MMI',ineq('12 13 23','1 2 3 123'),'1234'); run('CONTROL minus MMI',ineq('1 2 3 123','12 13 23'),'1234'); run('CONTROL SSA (not saturating on 1-3)',ineq('12 23','2 123'),'1234')
    run('CONTROL I(B:c)+I(B:o): valid, balanced reduction on (c,o), must pass',{frozenset('B'):2,frozenset('c'):1,frozenset('cB'):-1,frozenset('cBD'):1,frozenset('cD'):-1},'cBDo')
    rows=json.load(open('../../hec6/data/facets_n6.json')); rng=np.random.default_rng(5); sub=[frozenset(c) for k in range(1,7) for c in itertools.combinations('ABCDEF',k)]
    for j in rng.choice(len(rows),3,replace=False): q={s:c for s,c in zip(sub,rows[j]) if c}; run('CONTROL six-party facet %d'%j,q,'ABCDEFO'); run('CONTROL its negative',{k:-v for k,v in q.items()},'ABCDEFO')
    for i,q in enumerate(F): run('FACET %d'%i,q,P,cert); json.dump(cert,open('certs.json','w'))
    for i,q in enumerate(F):
        z=dict(q)
        for k,v in sg.items(): z[k]=z.get(k,0)-v
        run('REMAINDER %d = facet - I(A:B) (superbalanced, not valid)'%i,{k:v for k,v in z.items() if v},P)
    print('RESULT done',len(cert),'pairs certified',time.ctime(),flush=True)
