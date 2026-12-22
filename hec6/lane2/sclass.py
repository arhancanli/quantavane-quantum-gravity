"""For every antichain class with 5 labels: sample extreme valid inequalities with e(b)=1 (LHS AX_1..4, AB). Count those using all four regions,
and among them those with >= 2 distinct separated negative regions (not covered by Theorem A or B). Control: the K4 six-label class."""
import collections,json; from count import *; from homo import *
rng=np.random.default_rng(int(sys.argv[1])); sec=float(sys.argv[2]); t0=time.time(); C=[list(L) for L in classes(5) if antichain(L)]; C=[[3,5,6,9,10,12]]+C; st=[Stage([l for l in L if l not in(0,)]+[l for l in L if l==0]) for L in C]; seen=[dict() for _ in C]; n=[0]*len(C); rd=0
nm=lambda L:' '.join(format(x,'04b') for x in L)
def near(rng):     # structured graph: random local pattern with outside edges, not only generic noise
    c,W=local(rng); o=np.zeros(M); k=np.array([e[1]<16 for e in E]); o[k]=rng.integers(1,3,k.sum())*(rng.random(k.sum())<rng.choice([.2,.4,.7])); c=c/c.max()*2+o; c*=1+.05*rng.random(M); return c/c.sum()+1e-5*rng.random(M)
def rep(fin=False):
    tot=four=two=0; ctl=None; ex=None; rows={}
    for i,(L,s,d) in enumerate(zip(C,st,seen)):
        f=[k for k in d if all(k[:4])]; w=[k for k in f if (np.array(k[5:])[s.sep>0]>0).sum()>=2]; rows[nm(L)]=(n[i],len(d),len(f),len(w))
        if i==0: ctl=rows[nm(L)]
        else:
            tot+=len(d); four+=len(f); two+=len(w); ex=ex or (w and (L,w[0]))
    print('RESULT' if fin else 'state',f'{time.time()-t0:.0f}s samples per class',min(n),'| control six labels (samples, distinct, all four used, and >=2 sep. negative)',ctl,'| five labels: distinct',tot,'all four used',four,'with >=2 sep. negative',two,ex or '',flush=True); json.dump(rows,open('sclass.json','w'))
while __name__=="__main__" and time.time()-t0<sec:
    for i,s in enumerate(st):
        c=near(rng) if rng.random()<.6 else gen(rng,None); h,z,b=s.extract(c,0); n[i]+=1; seen[i][tuple(np.round(np.concatenate([z,b]),4))]=1
        if h<-TOL and i: print('FIVE FAIL',nm(C[i]),h,flush=True)
    rd+=1
    if rd%10==0: rep()
if __name__=="__main__": rep(True)
