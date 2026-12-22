"""QG3 lane 1, program 2 (shares no code with exact_lcc.py; standard library only). (a) own parser of the seven facets; (b) recount of all
subsets of positive terms, every up-closed one must carry a certificate; (c) exact check of each certificate; (d) star identity against
brute-force cuts on random integer stars; (e) facets on random two-heavy stars and on random stars with no heavy pair; (f) control (78)."""
import re,json,random,sys; from fractions import Fraction as Fr; from itertools import combinations
TEX=__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex'; P='ABCDEFGO'
def terms(tok):
    out=[];i=0;sg=1;mult=[1];c=1
    while i<len(tok):
        t=tok[i]
        if t=='>': sg=-1
        elif t.isdigit(): c=int(t)
        elif t=='(': mult.append(mult[-1]*c); c=1
        elif t==')': mult.pop()
        elif t[0]=='S': out.append((sum(1<<P.index(x) for x in t if x!='S'),sg*c*mult[-1])); c=1
        i+=1
    assert mult==[1]; return out
def facets():
    s=open(TEX).read(); s=s[s.index('label{app:facet-examples}'):]; F=[]
    for b in s.split(r'\begin{aligned}')[1:]:
        b=b.split(r'\end{aligned}')[0].replace(r'\geq','>'); tok=[''.join(ch for ch in t if ch not in '_{}') for t in re.findall(r'S_\{[A-Z]+\}|S_[A-Z]|\d+|[()>]',b)]
        q={}
        for J,v in terms(tok): q[J]=q.get(J,0)+v
        F.append({J:v for J,v in q.items() if v})
    return F
def mask(w): return sum(1<<P.index(x) for x in w)
def sep(q,a,b): return sum(v for J,v in q.items() if (J>>a^J>>b)&1)
def star(q,w,n):
    W=sum(w); t=0
    for J,v in q.items(): x=sum(w[i] for i in range(n) if J>>i&1); t+=v*min(x,W-x)
    return t
F=facets(); G=json.load(open('facets7.json')); same=[{mask(k):v for k,v in g.items()}==f for f,g in zip(F,G)]; print('START; facets',len(F),'parsers agree',same)
C=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'certs.json')); full=255; seen={}; nc=0; badc=0
for r in C:
    f=int(r['name'].split()[1]); q=F[f]; c,o=P.index(r['c']),P.index(r['o']); R={}
    for J,v in q.items():
        K=J if not J>>o&1 else full^J
        if K>>c&1: R[K^1<<c]=R.get(K^1<<c,0)+v
    R={k:v for k,v in R.items() if v}; pos=[k for k in R if R[k]>0]; have={frozenset(mask(x) for x in S):(lam,nu) for S,lam,nu in r['certs']}
    need=0; bco=sep(q,c,o)
    for z in range(1<<len(pos)):
        S={pos[j] for j in range(len(pos)) if z>>j&1}
        if any(k not in S and any(l&k==l for l in S) for k in pos): continue
        need+=1; cert=have.get(frozenset(S))
        if cert is None: badc+=1; continue
        lam={mask(k):Fr(v) for k,v in cert[0].items()}; nu=Fr(cert[1])
        ok=nu>=0 and all(R.get(k,0)<0 and 0<=v<=-2*R[k] for k,v in lam.items()) and 2*sum(R[k] for k in S)-bco-sum(lam.values())+nu>=0
        for i in range(8):
            if i not in(c,o): ok=ok and bco+sep(q,o,i)-2*sum(R[k] for k in S if k>>i&1)+sum(v for k,v in lam.items() if k>>i&1)-nu>=0
        badc+=not ok; nc+=1
    seen.setdefault(f,set()).add(frozenset((c,o))); assert need==len(have)
print('certificates checked',nc,'bad or missing',badc,'pairs per facet',{f:len(s) for f,s in sorted(seen.items())})
random.seed(7); idb=0; two=[]; bal=[]
for f,q in enumerate(F):
    for _ in range(300):
        c,o=random.sample(range(8),2); y=[0]*8
        for i in range(8): y[i]=0 if i in(c,o) else random.choice((0,1,2,3,5,8,13,random.randrange(40)))
        Y=sum(y); s=random.randint(0,Y); w=y[:]; w[c]=Y-s; w[o]=s; v=star(q,w,8); idv=sep(q,c,o)*(Y-s)+sum(sep(q,o,i)*y[i] for i in range(8) if i not in(c,o))
        for J,a in q.items():
            K=J if not J>>o&1 else full^J
            if K>>c&1: idv-=2*a*max(sum(y[i] for i in range(8) if K>>i&1 and i!=c)-s,0)
        idb+=v!=idv; two.append(v)
    for _ in range(1000):
        w=[random.randint(0,12) for _ in range(8)]; bal.append(star(q,w,8))
print('identity failures',idb,'of',len(two),'| min over two-heavy stars',min(two),'| min over arbitrary random stars',min(bal))
e={}
for z,sg in (('13 156 235 246 356 456 1245 1345',1),('1 2 3 35 46 56 145 1356 2456 12345',-1)):
    for t in z.split(): e[sum(1<<int(x)-1 for x in t)]=e.get(sum(1<<int(x)-1 for x in t),0)+sg
hv=[];ba=[]
for _ in range(60000):
    w=[random.randint(0,4) for _ in range(7)]; a=sorted(w)[-2:]; (hv if 2*sum(a)>=sum(w) else ba).append((star(e,w,7),w))
print('(78): stars with a heavy pair',len(hv),'min',min(hv)[0],'| stars without',len(ba),'min',min(ba))
def extract(w):
    """Split Bell pairs off a star one pair at a time: returns (residual star weights, {pair: g})."""
    w=[Fr(x) for x in w]; g={}; W=sum(w)
    for i in range(len(w)):
        if 2*w[i]>W: w[i]=W-w[i]; W=sum(w)
    while True:
        W=sum(w); c=[(w[i]+w[j]-W/2,i,j) for i,j in combinations(range(len(w)),2) if 2*(w[i]+w[j])>W]
        if not c: return w,g
        d,i,j=max(c); w[i]-=d; w[j]-=d; g[i,j]=g.get((i,j),0)+d
bad=neg=0; mn=0
for _ in range(1500):
    w=[random.choice((0,1,2,3,7,random.randrange(30))) for _ in range(8)]; r,g=extract(w); assert min(r)>=0
    for J in range(1,255):
        x=sum(w[i] for i in range(8) if J>>i&1); y=sum(r[i] for i in range(8) if J>>i&1)
        bad+=min(x,sum(w)-x)!=min(y,sum(r)-y)+sum(v for (i,j),v in g.items() if (J>>i^J>>j)&1)
    for q in F: v=star(q,w,8)-2*g.get((0,1),0); neg+=v<0; bad+=v!=star(q,r,8)
print('Bell extraction from stars: failures',bad,'| remainder facet-I(A:B) negative on',neg,'of',1500*7)
print('RESULT done')
