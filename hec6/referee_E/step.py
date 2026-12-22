# One step of Theorem E (and its iteration), exact verification of every claim. LP answers are only used to propose c'; they are
# rounded to rationals and everything is then checked in integers. Usage: step.py trials seed
import sys,random,itertools,math,numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from cuts import *
from lems_gen import rnd
T0=int(sys.argv[1]); R=random.Random(int(sys.argv[2]))
res=dict(cases=0,lp_ok=0,lp_ok_newlabels=0,lp_infeasible=0,round_fail=0,step_ok=0,step_bad=0,d1_breaks_Y=0,lemS_d_ok=0,reached_g=0,iter_stop=0,maxsteps=0,naive=0)
def toint(w):
    D=1
    for x in w.values(): D=D*Fr(x).denominator//math.gcd(D,Fr(x).denominator)
    return {e:int(Fr(x)*D) for e,x in w.items() if x},D
def entF(n,t,w):
    wi,D=toint(w); co=costs(n,wi); return [Fr(int(s),D) for s in ent(n,t,co)],co
def contract(n,t,w,P,extra):
    co=entF(n,t,w)[1]; K=smallest(argcuts(n,t,co,3)); U=[R.choice(argcuts(n,t,co,r)) for r in P]
    Kv=[v for v in range(n) if K>>v&1]; lab={v:tuple(u>>v&1 for u in U) for v in Kv}
    ids={lab[0]:0,lab[1]:1}; nn=t+2; mp={v:v for v in range(2,t+2)}
    for v in Kv:
        if lab[v] not in ids: ids[lab[v]]=nn; nn+=1
        mp[v]=ids[lab[v]]
    for v in range(n):
        if v not in mp: mp[v]=nn; nn+=1
    # new labels: joins and meets first, then random cube labels
    have=list(ids); new=[]
    for a in have:
        for b in have:
            for q in (tuple(x|y for x,y in zip(a,b)),tuple(x&y for x,y in zip(a,b))):
                if q not in ids and q not in new: new.append(q)
    cube=[q for q in itertools.product((0,1),repeat=len(P)) if q not in ids and q not in new]; R.shuffle(cube)
    # keep only labels with x_A=1 => anything (A row is the smallest region) - no pruning, just a size cap
    for q in (new+cube)[:extra]: ids[q]=nn; nn+=1
    w2={}
    for (a,b),x in w.items():
        i,j=sorted((mp[a],mp[b]))
        if i!=j: w2[i,j]=w2.get((i,j),0)+x
    return nn,w2,ids
def solve(nn,t,w,ids,P,F,S,g):
    """c' on pairs of labels. Exact data: w (contracted), S = entropies of the graph before contraction."""
    lv=sorted(ids.values()); inn=set(lv); prs=[(a,b) for a in lv for b in lv if a<b]; inv={v:q for q,v in ids.items()}
    wout={e:x for e,x in w.items() if not(e[0] in inn and e[1] in inn)}
    wi,D=toint(wout); co=costs(nn,wi); X,ix,_=table(nn); C=X[:,[ix[p] for p in prs]]
    A=[];b=[]
    for i,r in enumerate(P):
        row=[int(inv[a][i]!=inv[c][i]) for a,c in prs]; cH=sum(w.get(p,0)*z for p,z in zip(prs,row)); A.append(row); b.append(cH-g)
    m1=len(A); s=np.arange(1<<nn); reg=s&((1<<(t+2))-1); Kp=np.zeros(1<<nn,dtype=np.int64)
    for k,v in enumerate(lv): Kp|=((s>>v)&1)<<k
    for r in F:
        idx=s[reg==r]; best={}
        for q in idx:
            key=int(Kp[q]); c=int(co[q])
            if key not in best or c<best[key][0]: best[key]=(c,int(q))
        for c,q in best.values():
            A.append([-int(z) for z in C[q]]); b.append(-(S[r]-g-Fr(c,D)))
    A=np.array(A,dtype=float); scale=float(max([g]+[abs(x) for x in b])) or 1.0
    bf=np.array([float(x/g) for x in b])
    o=linprog(np.array([1+R.random()/8 for _ in prs]),A_ub=A,b_ub=bf,bounds=(0,None),method='highs')
    if o.status==2: return 'inf',None
    if o.status!=0: return 'err',None
    for den in (12,60,840,27720,10**6):
        cp={p:Fr(float(v)).limit_denominator(den)*g for p,v in zip(prs,o.x)}
        if check(nn,t,w,inn,cp,P,F,S,g): return 'ok',cp
    return 'round',None
def withK(w,inn,cp): return {**{e:x for e,x in w.items() if not(e[0] in inn and e[1] in inn)},**{e:x for e,x in cp.items() if x}}
def check(nn,t,w,inn,cp,P,F,S,g):
    S2,_=entF(nn,t,withK(w,inn,cp)); return all(S2[r]<=S[r]-g for r in P) and all(S2[r]>=S[r]-g for r in F)
def step(n,t,w,P,F,S0,x,g0):
    """one step from a graph whose vector is in R_x; returns new graph, new x"""
    S,_=entF(n,t,w); g=(S[1]+S[2]-S[3])/2; assert g==g0-x
    for ex in (0,3):
        nn,w2,ids=contract(n,t,w,P,ex)
        if nn>12: return 'big',None,None,None
        st,cp=solve(nn,t,w2,ids,P,F,S,g)
        if st=='ok': break
    if st!='ok': return st,None,None,None
    if ex: res['lp_ok_newlabels']+=1
    inn=set(ids.values()); ns=list(range(4,1<<(t+2),4))+[3]
    c0={p:w2.get(p,Fr(0)) for p in cp}
    # step bound of Lemma S, exact: margin = min over M of c(M,K-M)-w(M), over old labels
    old=sorted(v for v in inn if v in (0,1) or any(v in e for e,z in w2.items() if z)); inner=[v for v in old if v>1]
    marg=None
    for q in range(1,1<<len(inner)):
        M={v for k,v in enumerate(inner) if q>>k&1}
        z=sum(x*(1 if (a in M)!=(b in M) else 0)*(1 if a in inn and b in inn else -1) for (a,b),x in w2.items())
        marg=z if marg is None else min(marg,z)
    assert marg is None or marg>0          # contracted K is still the SMALLEST min cut
    loss=sum(max(Fr(0),c0[p]-cp[p]) for p in cp)
    d=Fr(1) if marg is None or loss==0 else min(Fr(1),marg/(2*loss))
    def Sd(d):
        wd=withK(w2,inn,{p:(1-d)*c0[p]+d*cp[p] for p in cp}); return entF(nn,t,wd)[0],wd
    S1,_=Sd(Fr(1)); big_ok=all(S1[r]==S[r] for r in ns)
    if not big_ok: res['d1_breaks_Y']+=1
    # try larger d first (exact breakpoint not needed), the Lemma S value is the guaranteed fallback
    A,wA=Sd(d); ok=all(A[r]==S[r] for r in ns) and all(A[r]<=S[r]-d*g for r in P) and all(A[r]>=S[r]-d*g for r in F)
    inR=all(A[r]<=S0[r]-x-d*g for r in P) and all(A[r]>=S0[r]-x-d*g for r in F)
    res['lemS_d_ok']+=ok
    if not(ok and inR): return 'bad',None,None,None
    dd=Fr(1)
    while dd>2*d:
        dl=Fr(math.floor(dd*64),64) if dd*64>=1 else dd
        B,wB=Sd(dl)
        if all(B[r]==S[r] for r in ns):
            assert all(B[r]<=S0[r]-x-dl*g for r in P) and all(B[r]>=S0[r]-x-dl*g for r in F) and all(B[r]==S0[r] for r in ns)
            d,wA=dl,wB; break
        dd=dd*Fr(3,4)
    return 'ok',nn,wA,x+d*g
def chains(t):
    F={1,1|((1<<(t+2))-4)}
    for _ in range(2):
        p=list(range(t)); R.shuffle(p); z=0
        for i in p: z|=4<<i; F.add(1|z)
    return sorted(F)
if __name__=='__main__':
    while res['cases']<T0:
        t=R.choice([3,4]); n,w=rnd(R,t,R.choice([2,3,4]),R.choice([0,1]))
        if n>9: continue
        w={e:Fr(x) for e,x in w.items()}
        S,co=entF(n,t,w); g=(S[1]+S[2]-S[3])/2; K=smallest(argcuts(n,t,co,3))
        if g<=0 or bin(K).count('1')<4: continue
        full=(1<<(t+2))-4; P=sorted({1,1|full}|{1|4*R.randrange(1<<t) for _ in range(R.choice([2,3,4]))}); F=chains(t)
        res['cases']+=1; x=Fr(0); nn,ww=n,w; k=0
        while x<g and k<8:
            try: st,a,b,c=step(nn,t,ww,P,F,S,x,g)
            except OverflowError:
                if k==0: res['round_fail']+=1
                break      # numbers too large for exact int64 tables: iteration abandoned, never counted as a success
            k+=1
            if st=='ok':
                if k==1: res['lp_ok']+=1; res['step_ok']+=1
                nn,ww,x=a,b,c
                if nn>11 or max([z.denominator for z in ww.values()]+[1])>10**6: break
            else:
                if k==1: res[{'inf':'lp_infeasible','round':'round_fail','err':'round_fail','bad':'step_bad','big':'round_fail'}[st]]+=1
                elif st=='bad': res['step_bad']+=1
                break
        res['maxsteps']=max(res['maxsteps'],k); res['reached_g' if x==g else 'iter_stop']+=1
    print('RESULT',res)
