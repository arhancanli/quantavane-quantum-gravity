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
CASES=json.loads("""@@CASES@@""")
SEC=float(os.environ.get('SEC','9000')); NW=int(os.environ.get('NW','0')) or max(1,min((os.cpu_count() or 4)-8,200)) if (os.cpu_count() or 4)>16 else (os.cpu_count() or 4); T0=time.time(); F=63
def exact(U,d):
    if not any(list(d['S'])==(list(U) if o==6 else rt.swap_purifier(U,6,o)) for o in range(7)): return None
    E,V=d['E'],d['T']; w=np.asarray(d['w']); S=d['S']; tid=d['tid']
    for k in list(range(1,61))+[72,84,90,120,180,240,360,420,840]:
        z=np.rint(w*k).astype(np.int64)
        if np.abs(w*k-z).max()>2e-3: continue
        ed=[(E[i][0],E[i][1],int(z[i])) for i in np.nonzero(z)[0]]
        if all(maxflow(len(V),ed,[tid[i] for i in range(6) if m>>i&1],[tid[i] for i in range(7) if not(i<6 and m>>i&1)])==k*S[m] for m in range(1,64)): return k,ed,tid
    return None
def job(i):
    U=CASES[i]['U']; t=time.time(); e=None; st='timeout'; info=[]
    for sd in range(1,40):
        left=SEC-(time.time()-T0)
        if left<20: break
        try: d=colgen2(U,6,tlimit=min(left,200+150*sd),limit=20000,seed=100*i+sd); st=d['status']; e=exact(U,d['sol']) if st=='realisable' else None; info.append((sd,st,d.get('used'),d.get('types'),d.get('rounds'),round(d.get('sec',0),1),d.get('lo')))
        except Exception as x: st='error '+repr(x)[:100]; info.append((sd,st)); continue
        if e or st=='not': break
    r=dict(i=i,J=CASES[i].get('J'),s=st,x=bool(e),info=info,U=U,G=e,sec=round(time.time()-t)); open('cases.jsonl','a').write(json.dumps(r)+'\n'); print(i,r['J'],st,'EXACT' if e else '',info[-1],r['sec'],'s',flush=True); return i,st,bool(e)
if __name__=='__main__':
    c=colgen2([0]+[int((m&7)!=0) for m in range(1,64)],6); b=colgen2([0]+[int((m&1)!=(m>>1&1)) for m in range(1,64)],6); print('CONTROLS GHZ',c['status'],'Bell',b['status'],'cpus',os.cpu_count(),'cases',len(CASES),flush=True); assert c['status']=='not' and b['status']=='realisable'
    N=int(os.environ.get('NC','0')) or len(CASES)
    with mp.get_context('fork').Pool(NW,maxtasksperchild=1) as P: R=list(P.imap_unordered(job,range(N)))
    print('FINAL cases',len(R),'realisable with exact graph',sum(x for _,_,x in R),'NOT realisable',[i for i,s,_ in R if s=='not'],'undecided',[i for i,s,x in R if not x and s!='not'],flush=True)
