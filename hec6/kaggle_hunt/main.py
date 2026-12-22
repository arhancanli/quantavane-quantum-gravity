"""Six-party targets made by merging two parties of public seven-party extreme rays (arXiv 2611.21726, ancillary file). For each pair with positive
mutual information, is the vector minus its Bell pairs still a min-cut vector? Every yes carries an integer graph checked by integer max-flow."""
import os,sys,subprocess,json,time,lzma,base64
os.environ.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
try: import highspy
except ImportError: subprocess.run([sys.executable,'-m','pip','install','-q','highspy'],check=True)
FILES=json.loads(r'''@@FILES@@'''); D=os.path.abspath('w'); os.makedirs(D,exist_ok=True)
for f,s in FILES.items(): open(f'{D}/{f}','w').write(s)
subprocess.run(['g++' if subprocess.run(['which','g++'],capture_output=True).returncode==0 else 'c++','-O2','-std=c++17','-o',D+'/ntypes_partial',D+'/ntypes_partial.cpp'],check=True)
sys.path.insert(0,D); import random,itertools,collections,multiprocessing as mp; import numpy as np; import rt; from colgen2 import colgen2; from mf import maxflow
RAW=lzma.decompress(base64.b85decode('@@BLOB@@')); ROWS=[[0]+list(RAW[i:i+127]) for i in range(0,len(RAW),127)]
SEC=float(os.environ.get('SEC','9000')); NW=int(os.environ.get('NW','0')) or max(1,min((os.cpu_count() or 4)-8,200)) if (os.cpu_count() or 4)>16 else (os.cpu_count() or 4); T0=time.time(); F=63
def merge(S,p,q):
    old=[x for x in range(8) if x!=q]; k=old.index(7) if q!=7 else old.index(p); pur=old[k]; named=[x for x in old if x!=pur]; T=[0]*64
    for m in range(1,64):
        M=0
        for i,x in enumerate(named):
            if m>>i&1: M|=1<<x; M|=(1<<q if x==p else 0)
        T[m]=S[M] if not M>>7&1 else S[255^M]
    return T
def exact(U,d):
    if not any(list(d['S'])==(list(U) if o==6 else rt.swap_purifier(U,6,o)) for o in range(7)): return None
    E,V=d['E'],d['T']; w=np.asarray(d['w']); S=d['S']; tid=d['tid']
    for k in list(range(1,61))+[72,84,90,120,180,240,360,420,840]:
        z=np.rint(w*k).astype(np.int64)
        if np.abs(w*k-z).max()>2e-3: continue
        ed=[(E[i][0],E[i][1],int(z[i])) for i in np.nonzero(z)[0]]
        if all(maxflow(len(V),ed,[tid[i] for i in range(6) if m>>i&1],[tid[i] for i in range(7) if not(i<6 and m>>i&1)])==k*S[m] for m in range(1,64)): return k,ed,tid
    return None
def worker(w):
    rg=random.Random(77000+w); out=open(f'out_{w}.jsonl','a'); seen=set()
    def log(**r): out.write(json.dumps(r)+'\n'); out.flush()
    while time.time()-T0<SEC:
        S=rg.choice(ROWS); p,q=rg.sample(range(8),2); T=merge(S,p,q); val=lambda M:(T[F^(M&F)] if M>>6 else T[M]) if (M&F)!=F or not M>>6 else 0
        for X,Y in itertools.combinations(range(7),2):
            I=val(1<<X)+val(1<<Y)-val(1<<X|1<<Y)
            if I<=0 or time.time()-T0>SEC: continue
            U=[0]+[2*T[m]-I*((m>>X&1)!=(m>>Y&1 if Y<6 else 0)) for m in range(1,64)]; g=int(np.gcd.reduce(U)); U=[int(u)//g for u in U]; k=tuple(U)
            if k in seen: continue
            seen.add(k); t=time.time(); st='error'; e=None
            for sd in range(1,6):
                try: d=colgen2(U,6,tlimit=150,limit=6000,seed=sd); st=d['status']; e=exact(U,d['sol']) if st=='realisable' else None
                except Exception as x: st='error '+repr(x)[:80]; continue
                if e or st=='not': break
            log(s=st,x=bool(e),n=sd,sec=round(time.time()-t,1),U=U,G=e)
def summary(tag):
    C=collections.Counter(); K=set(); bad=[]
    for i in range(NW):
        try:
            for l in open(f'out_{i}.jsonl'):
                r=json.loads(l); C[r['s']+('/exact' if r['x'] else '')]+=1; K.add(tuple(sorted(r['U'][1:]))); 
                if not r['x']: bad.append(r)
        except (FileNotFoundError,ValueError): pass
    print(f'{tag} {time.time()-T0:.0f}s workers {NW} verdicts {sum(C.values())} distinct value lists {len(K)}',dict(C),'without an exact graph',len(bad),[r['U'] for r in bad if r['s']=='not'][:3],flush=True); return bad
if __name__=='__main__':
    c=colgen2([0]+[int((m&7)!=0) for m in range(1,64)],6); b=colgen2([0]+[int((m&1)!=(m>>1&1)) for m in range(1,64)],6); print('CONTROL four-party GHZ (must be not):',c['status'],'| Bell pair (must be realisable):',b['status'],'| cpus',os.cpu_count(),'rows',len(ROWS),flush=True); assert c['status']=='not' and b['status']=='realisable'
    ps=[mp.get_context('fork').Process(target=worker,args=(i,)) for i in range(NW)]; [p.start() for p in ps]; last=0
    while any(p.is_alive() for p in ps) and time.time()-T0<SEC+1000:
        time.sleep(5)
        if time.time()-last>300: last=time.time(); summary('PROGRESS')
    [p.kill() for p in ps if p.is_alive()]; bad=summary('FINAL'); json.dump(bad,open('no_exact_graph.json','w'))
    with open('all.jsonl','w') as o: [o.write(open(f'out_{i}.jsonl').read()) for i in range(NW) if os.path.exists(f'out_{i}.jsonl')]
    import gzip,shutil
    with open('all.jsonl','rb') as a, gzip.open('all.jsonl.gz','wb',9) as b: shutil.copyfileobj(a,b)
    if os.path.getsize('all.jsonl.gz')>0: os.remove('all.jsonl'); [os.remove(f'out_{i}.jsonl') for i in range(NW) if os.path.exists(f'out_{i}.jsonl')]
    shutil.rmtree('w',ignore_errors=True)
