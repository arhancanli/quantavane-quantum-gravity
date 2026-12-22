"""For each labelling (masks J, order u0.. v0..) in a file: build the wedge, S' = S - g b_AB, find a realising graph (hec6/colgen.py), check it exactly with exact39.check and again with cand.mincut.
Appends one JSON line per case; skips finished ones. usage: batch.py shape nu nv t infile outfile seconds"""
import sys,json,os,time,pickle; H=os.path.dirname(os.path.abspath(__file__)); inf,outf=map(os.path.abspath,sys.argv[5:7]); sh,nu,nv,t=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
import numpy as np; os.chdir(H); sys.path[:0]=[H]; import cand; from tcount import target,swap
labs=[l.split() for l in open(inf) if l.strip()]; done={tuple(json.loads(l)['J']) for l in open(outf)} if os.path.exists(outf) else set(); jobs=[]
for l in labs:
    J=tuple(map(int,l[:nu+nv]))
    if J in done: continue
    k=lambda j: bin(j).count('1'); import itertools
    txt=' '.join(f'x{i}:'+'|'.join(''.join(map(str,c)) for c in itertools.combinations([a for a in range(t) if j>>a&1],(k(j)+1)//2)) for i,j in enumerate(J)); jobs.append((J,target(sh,nu,nv,t,txt)))
os.chdir(H+'/..'); sys.path[:0]=[H+'/..']; from colgen import colgen; from exact39 import check; T0=time.time()
for J,(T,N,g2,G) in jobs:
    if time.time()-T0>float(sys.argv[7]): print('TIME LIMIT'); break
    t0=time.time(); d=colgen(T,N,tlimit=600); r=dict(J=J,g2=g2,status=d['status'],lo=d.get('lo'),sec=round(time.time()-t0,1),target=T)
    if d['status']=='realisable':
        s=d['sol']; ch=check(T,s); r['exact39']=ch
        if ch:
            D=ch[0]; w=np.rint(np.asarray(s['w'])*D).astype(int); S=list(s['S']); o=next(o for o in range(N+1) if S==(T if o==N else swap(T,N,o))); term=list(s['tid'])
            if o<N: term[o],term[N]=term[N],term[o]
            ed=[(s['E'][i][0],s['E'][i][1],int(w[i])) for i in range(len(w)) if w[i]]; use=sorted({x for e in ed for x in e[:2]}-set(term)); ix={v:i for i,v in enumerate(term+use)}; ed=[(ix[a],ix[b],c) for a,b,c in ed]
            ok=all(cand.mincut(len(ix),ed,[i for i in range(N) if m>>i&1],[N]+[i for i in range(N) if not m>>i&1])==D*T[m] for m in range(1,1<<N)); r.update(D=D,second_check=ok,edges=ed)
    open(outf,'a').write(json.dumps(r)+'\n'); print(J,r['status'],'lo',r.get('lo'),'exact',r.get('exact39'),'second',r.get('second_check'),r['sec'],'s',flush=True)
print('DONE',time.strftime('%H:%M'))
