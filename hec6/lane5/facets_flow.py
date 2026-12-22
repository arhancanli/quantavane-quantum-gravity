"""As facets49.py, with the exact flow LP (interior point) of khunt.py."""
"""Published seven-party facets (2611.21726 B.3): controls first (facet valid; facet minus Bell part must be negative somewhere), then each facet
with one of its six other terminals emptied, Bell part removed: is it still valid? One LP each, resumable JSONL."""
import sys,json,os,time; sys.path.insert(0,'../../lcc'); from lcc_test import parse; from genc import *; import pc
_new=pc.newlp
def newlp():
    h=_new(); h.setOptionValue('time_limit',900.0); h.setOptionValue('simplex_iteration_limit',10**7); return h
pc.newlp=newlp
tex=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex').read(); FA=parse(tex[tex.index('label{app:facet-examples}'):]); O='CDEFGO'; F=64
def conv(q):
    out={}
    for J,c in q.items():
        J=set(J) if 'B' not in J else set('ABCDEFGO')-set(J); r=sum(1<<i for i,x in enumerate(O) if x in J)+(0 if 'A' in J else F); out[r]=out.get(r,0)+c
    return {r:c for r,c in out.items() if c}
import highspy
inf=highspy.kHighsInf
NORM=globals().get('NORM',10.0)
def flowlp(cb,zz,bb,tl,verbose=False):               # exact polynomial-size form: every negative entropy is a flow. returns (minimum, status, c)
    N=np.nonzero(bb>0)[0]; M=cb.M; nv=cb.nv; k=len(N); eu,ev=cb.eu,cb.ev; h=highspy.Highs(); [h.setOptionValue(a,b) for a,b in (('output_flag',verbose),('threads',1),('solver','ipm'),('run_crossover','off'),('time_limit',float(tl)))]
    n=M+2*k*M; cost=np.zeros(n); cost[:M]=zz[cb.dr]; val=[]; ri=[]; ci=[]; lo=[]; up=[]; nr=0
    ri.append(np.zeros(M,int)); ci.append(np.arange(M)); val.append(np.ones(M)); lo.append([-inf]); up.append([NORM]); nr=1
    for j,r in enumerate(N):
        p=M+2*j*M; q=p+M; e=np.arange(M); ri+=[nr+e]*3; ci+=[p+e,q+e,e]; val+=[np.ones(M),np.ones(M),-np.ones(M)]; lo.append([-inf]*M); up.append([0.0]*M); nr+=M
        side=np.zeros(nv,int); 
        for t in range(cb.n+2): side[cb.tn[t]]=1 if cb.mask[r]>>t&1 else 2
        src=(side==1); cost[p:q]-=bb[r]*(src[eu].astype(float)-src[ev]); cost[q:q+M]+=bb[r]*(src[eu].astype(float)-src[ev])
        free=np.nonzero(side==0)[0]; row=np.full(nv,-1); row[free]=nr+np.arange(len(free))
        for a,sg in ((eu,1.0),(ev,-1.0)):
            m=row[a]>=0; ri+=[row[a][m]]*2; ci+=[p+e[m],q+e[m]]; val+=[np.full(m.sum(),sg),np.full(m.sum(),-sg)]
        lo.append([0.0]*len(free)); up.append([0.0]*len(free)); nr+=len(free)
    ri=np.concatenate(ri); ci=np.concatenate(ci); val=np.concatenate(val); o=np.lexsort((ri,ci)); ri,ci,val=ri[o],ci[o],val[o]
    lp=highspy.HighsLp(); lp.num_col_=n; lp.num_row_=nr; lp.col_cost_=cost; lp.col_lower_=np.zeros(n); lp.col_upper_=np.full(n,inf); lp.row_lower_=np.concatenate(lo).astype(float); lp.row_upper_=np.concatenate(up).astype(float)
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise; lp.a_matrix_.start_=np.searchsorted(ci,np.arange(n+1)).astype(np.int32); lp.a_matrix_.index_=ri.astype(np.int32); lp.a_matrix_.value_=val; h.passModel(lp); h.run()
    inf_=h.getInfo(); return inf_.objective_function_value,str(h.getModelStatus()).split('.')[-1],np.maximum(np.array(h.getSolution().col_value)[:M],0) if n else None
W=['5ACDE 4BCDF 4BCEG 5ACFG > 4B 2ADE 3ACEF 2BCDEF 1ACDG 2AFG 2BCEFG','4ABCE 7ACEF 6BDEF 6BCEG 5ADEG > 1A 5B 3ACE 1ACDE 3BCDE 2BCDEF 1BCG 1DG 1ADG 3ABCEG 1ACFG 1BCFG 2ADFG 1BDFG',
 '8ABDE 12ACEF 10BDEF 8BCEG 10ADEG > 8B 6ADE 2BCDE 2ACF 2AEF 2BEF 4ABDEF 4BCDEG 6ACFG 2BCFG 2BDFG 2AEFG','5ACDE 4ABDF 6BCDF 4BCEG 5ACFG > 4B 1BCD 2ACE 1BCF 2ADF 4ABCDF 1ADEF 2BDEF 2ACG 1ADFG 2BDFG',
 '5ACDE 4BCDF 4BCEG 5ACFG > 4B 2AC 1ACDF 1BCEF 1ADEF 2AEG 1BDEG 2AEFG 2BCEFG','7ACDE 7BCDF 9BCEG 8ACFG 6CEFG > 7B 1CE 2ACE 3ACEF 1BCEF 1ADEF 2BDEF 3AEG 4CFG 1ACDFG 3AEFG 1BEFG 5BCEFG',
 '7ACDE 9BCDF 7BCEG 8ACFG 6CDFG > 7B 1CD 2ACD 3ADF 3ACDG 1BCDG 1ADEG 2BDEG 4CFG 3ADFG 1BDFG 5BCDFG 1ACEFG']
import re
def wit(s):
    l,r=s.split('>'); f=lambda z,g:{frozenset(a[1]):g*int(a[0]) for a in re.findall(r'(\d+)([A-Z]+)',z)}; q=f(l,1)
    for k,v in f(r,-1).items(): q[k]=q.get(k,0)+v
    return q
FA=FA+[wit(s) for s in W]

jobs=[(i,'valid') for i in range(7,14)]+[(i,'minusbell') for i in range(7,14)]+[(i,v) for i in range(7) for v in range(6)]; P='facets_flow.jsonl'
done={tuple(json.loads(l)['k']) for l in open(P)} if os.path.exists(P) else set(); T0=time.time()
for i,w in jobs:
    if (i,w) in done or time.time()-T0>float(sys.argv[1]): continue
    q=conv(FA[i]); n=6
    if w=='minusbell': q=bellpart(q,6)
    elif w!='valid': q=empty(q,6,w); n=5; bell=sum(c for r,c in q.items() if r<32); q=bellpart(q,5)
    t=time.time(); R=[r for r,c in q.items() if c>0]; cb=GenCube(n,R,20000); zz=np.array([q[r] for r in R],float); bb=np.zeros(cb.nr)
    for r,c in q.items():
        if c<0: bb[r]=-c
    fv,st,c=flowlp(cb,zz,bb,900); val=float(zz@np.array([c[cb.dr==j].sum() for j in range(len(R))])-bb@cb.S(c)[0])
    o=dict(k=(i,w),status=st,lp=round(float(fv),7),val=round(val,6),labels=cb.nv,edges=cb.M,neg=int((bb>0).sum()),pos=len(R),seppos=sum(r<(1<<n) for r in R),sepneg=sum(1 for r,c in q.items() if c<0 and r<(1<<n)),bell=bell if n==5 else None,sec=round(time.time()-t,1))
    open(P,'a').write(json.dumps(o)+'\n'); print(o,flush=True)
print('PASS DONE',flush=True)
