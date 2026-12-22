"""Checks quoted in paper/main.tex, section 'An exact certificate and small computations'. Integers only in every verdict.
Run from paper/checks:  nice -n 10 python3 paper_checks.py > paper_checks.log 2>&1"""
import sys,os,json,re,hashlib,itertools,time
HERE=os.path.dirname(os.path.abspath(__file__)); QG=os.path.dirname(os.path.dirname(HERE)); H=os.path.join(QG,'hec6'); SCR=__import__('os').environ['QG_ROOT']+'/external/'
os.chdir(H); sys.path[:0]=[H,os.path.join(H,'referee_method'),os.path.join(H,'method')]
import verify_hard, rt; from colgen2 import colgen2
exec(open('verify_flow.py').read().split('import itertools,sys')[0])          # integer max-flow (Dinic, Python ints)
import numpy as np, scipy.sparse as sp; from scipy.sparse.csgraph import maximum_flow
P='ABCDEFGO'
def log(*a): print(*a,flush=True)
def bellv(N): return [0]+[int((m&1)!=(m>>1&1)) for m in range(1,1<<N)]
def flows(n,ed,term,N,D=1):                                                   # all entropies, two flow programs
    out=[0]
    for m in range(1,1<<N):
        A=[term[i] for i in range(N) if m>>i&1]; B=[term[i] for i in range(N+1) if not(i<N and m>>i&1)]
        f=maxflow(n,ed,A,B); W=np.zeros((n+2,n+2),np.int32)
        for u,v,w in ed: W[u,v]+=w; W[v,u]+=w
        W[n,A]=10**8; W[B,n+1]=10**8; g=maximum_flow(sp.csr_matrix(W),n,n+1).flow_value; assert f==g,(m,f,g); out.append(f)
    return out
def exact_graph(T,N,d):                                                       # rationalise and check against T in the original frame
    s=d['sol']; w=np.asarray(s['w']); o=next(o for o in range(N+1) if list(s['S'])==(list(T) if o==N else rt.swap_purifier(T,N,o)))
    tid=s['tid']; term=[0]*(N+1)
    for i in range(N+1): term[(N if i==o else o if i==N else i)]=tid[i]
    if o==N: term=list(tid)
    for D in list(range(1,121))+[144,168,180,240,360,420,720,840]:
        z=np.rint(w*D).astype(np.int64)
        if np.abs(w*D-z).max()>2e-3: continue
        ed=[(int(s['E'][i][0]),int(s['E'][i][1]),int(z[i])) for i in np.nonzero(z)[0]]
        if flows(len(s['T']),ed,term,N)==[D*x for x in T]:
            used=sorted({v for e in ed for v in e[:2]}|set(term)); ix={v:i for i,v in enumerate(used)}
            return dict(denominator=D,vertices=len(used),party_vertices=[ix[t] for t in term],edges=[[ix[a],ix[b],c] for a,b,c in ed])
    return None
# 1. facets for five parties and the seven facets of Ju and Czech
f5=json.load(open('data/facets_n5.json')); log('n5 file type',type(f5).__name__,str(f5)[:200])
# 2. G of Figure 1: all cuts enumerated
import bellx
inner,E,=bellx.G7[0],bellx.G7[1]; ids={v:i for i,v in enumerate(inner)}; ids.update({p:11+i for i,p in enumerate(P)}); ed=[(ids[u],ids[v],w) for u,v,w in E]
def brute(ed,n_in,terms,N):
    best=[10**9]*(1<<N); U=np.arange(1<<n_in,dtype=np.int64)
    for m in range(1<<N):
        side=lambda v:(U>>v&1) if v<n_in else np.full(len(U),sum((m>>i&1) for i in range(N) if terms[i]==v and i<N)>0,dtype=np.int64)
        c=np.zeros(len(U),np.int64)
        for u,v,w in ed: c+=w*(side(u)!=side(v))
        best[m]=int(c.min())
    return best
SG=brute(ed,11,list(range(11,19)),7); assert SG==flows(19,ed,list(range(11,19)),7)
q=lambda s:sum(1<<P.index(c) for c in s)
L=[(5,'ACDE'),(4,'BCDF'),(4,'BCEG'),(5,'ACFG')]; R=[(4,'B'),(2,'ADE'),(3,'ACEF'),(2,'BCDEF'),(1,'ACDG'),(2,'AFG'),(2,'BCEFG')]
val=lambda S:sum(c*S[q(x)] for c,x in L)-sum(c*S[q(x)] for c,x in R); log('G: I(A:B)=',SG[1]+SG[2]-SG[3],' (14) on s(G)=',val(SG),' (14) on the Bell pair AB=',val(bellv(7)))
sep=lambda x,a,b:(a in x)!=(b in x)
bv={a+b:sum(c for c,x in L if sep(x,a,b))-sum(c for c,x in R if sep(x,a,b)) for a,b in itertools.combinations(P,2)}
log('(14): nonzero Bell values',{k:(v,sum(sep(x,*k) for _,x in L)) for k,v in bv.items() if v},'(value, positive regions separating the pair)')
rows='''0000 0000000000000000 0001 0000001100001110 1000 0000111101000000 1001 0000111110011100 0100 0000000001100011 0101 0000001111101111 1100 0000110001110000 1101 0000101111111000
0010 0000000001100011 0011 0000000000011111 1010 0000111111100011 1011 0000101110011011 0110 1111000001100011 0111 0000000001101011 1110 0000100001100011 1111 0000001111110011'''.split()
f=dict(zip(rows[::2],rows[1::2])); lw=[c for c,_ in L]; ham=lambda a,b:sum(x!=y for x,y in zip(a,b)); rb=[x for c,x in R for _ in range(c)]
log('(14): contraction',all(ham(f[x],f[y])<=sum(w for w,a,b in zip(lw,x,y) if a!=b) for x in f for y in f),'boundary',all(f[''.join(str(int(p in x)) for _,x in L)]==''.join(str(int(p in x)) for x in rb) for p in P))
# 3. certificate
C=json.load(open('method/cert_row1_minus_bell.json')); lines=open(SCR+'czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt').read().split('\n'); log('catalogue header',lines[0][:60],'...',lines[0][-40:],'data lines',sum(1 for x in lines[1:] if x.strip()))
S=[0]+[int(x) for x in lines[2].split(',')]; I=S[1]+S[2]-S[3]; T=[2*x-I*y for x,y in zip(S,bellv(7))]; g=np.gcd.reduce(T)
log('second data line: I(A:B)=',I,'gcd of 2S-I*b',int(g),'purifier in certificate',C['purifier'],'target equal',T==C['target'],'verify_hard',verify_hard.hard(C,T)); log('catalogue file sha256',hashlib.sha256(open(SCR+'czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt','rb').read()).hexdigest()); log('certificate sha256',hashlib.sha256(open('method/cert_row1_minus_bell.json','rb').read()).hexdigest()); log('S =',S)
log('cuts',len(C['cuts']),'alpha',len(C['alpha']),'sum alpha',sum(C['alpha'].values()),'sum b',sum(b for _,b,_ in C['cuts']))
out={}
# 4. all 15 ways to identify two of C,D,E,F,G,O
LAB='CDEFGO'; t0=time.time(); good=0
for a,b in itertools.combinations(LAB,2):
    lab=[x for x in LAB if x!=b]; nm={'A':0,'B':1}; nm.update({x:i+2 for i,x in enumerate(lab)}); nm[b]=nm[a]
    e2=[(u,v,w) for u,v,w in [((ids[u] if u in inner else 11+nm[u]),(ids[v] if v in inner else 11+nm[v]),w) for u,v,w in E]]; s=flows(18,e2,list(range(11,18)),6); i=s[1]+s[2]-s[3]
    t=[2*x-i*y for x,y in zip(s,bellv(6))]; t=[x//2 for x in t] if all(x%2==0 for x in t) else t; r=None
    for seed in range(3):
        d=colgen2(t,6,tlimit=150,limit=6000,seed=seed); r=exact_graph(t,6,d) if d['status']=='realisable' else None
        if r: break
    good+=bool(r); out[a+b]=dict(I=i,target=t,graph=r); log('merge',a,b,'I=',i,d['status'],'exact graph',bool(r),r and (r['denominator'],r['vertices'],len(r['edges'])),round(time.time()-t0)); json.dump(out,open(os.path.join(HERE,'merges15.json'),'w'))
log('RESULT merges exact',good,'of 15')
# 5. exact graph for the catalogued vector itself
for seed in range(3):
    d=colgen2(S,7,tlimit=300,limit=6000,seed=seed); r=exact_graph(S,7,d) if d['status']=='realisable' else None; log('row S itself',d['status'],'types',d.get('types'),'exact',bool(r),r and (r['denominator'],r['vertices'],len(r['edges'])),round(time.time()-t0))
    if r: json.dump(dict(S=S,graph=r),open(os.path.join(HERE,'row_graph.json'),'w')); break
log('DONE')
