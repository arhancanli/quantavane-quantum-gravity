import json,re,sys,os
sys.argv=['x','0']; D=__import__('os').environ['QG_ROOT']+'/hec6/lane5/'; os.chdir(D); sys.path[:0]=[D,'../../lcc']
src=open('facets_flow.py').read(); pre=src[:src.index('\njobs=[')]; ns={'__name__':'b'}; exec(compile(pre,'pre','exec'),ns); C=[{str(r):c for r,c in ns['conv'](q).items()} for q in ns['FA']]; print('inequalities',len(C),[len(c) for c in C])
FL=src[src.index('def flowlp('):src.index("W=[")]
F={'pc.py':open('pc.py').read(),'genc.py':open('genc.py').read(),'mc.cpp':open('mc.cpp').read()}
assert not any(re.search(r'/Users|arhan|quantavane',v) for v in F.values()),[k for k,v in F.items() if re.search(r'/Users|arhan|quantavane',v)]
M='''"""Seven published seven-party facets with one terminal emptied: remove the Bell part, is the five-terminal inequality still valid? One exact flow LP
per case (interior point). Controls first: seven valid inequalities (minimum 0) and seven known failures (minimum below 0)."""
import os,sys,subprocess,json,time
os.environ.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
try: import highspy
except ImportError: subprocess.run([sys.executable,'-m','pip','install','-q','highspy'],check=True)
F=json.loads(r"""@@F@@"""); D=os.path.abspath('w'); os.makedirs(D,exist_ok=True); [open(D+'/'+k,'w').write(v) for k,v in F.items()]
subprocess.run(['g++' if sys.platform!='darwin' else 'c++','-O2','-std=c++17','-shared','-fPIC','-o',D+'/libmc.dylib',D+'/mc.cpp'],check=True)
os.chdir(D); sys.path.insert(0,D); import multiprocessing as mp; import numpy as np, highspy; from genc import *; inf=highspy.kHighsInf; NORM=globals().get('NORM',10.0)
@@FL@@
C=[{int(r):c for r,c in q.items()} for q in json.loads("""@@C@@""")]; TL=float(os.environ.get('TL','7200')); T0=time.time()
def job(k):
    i,w=k; q=C[i]; n=6; t=time.time()
    try:
        if w=='minusbell': q=bellpart(q,6)
        elif w!='valid': q=bellpart(empty(q,6,w),5); n=5
        R=[r for r,c in q.items() if c>0]; cb=GenCube(n,R,40000); zz=np.array([q[r] for r in R],float); bb=np.zeros(cb.nr)
        for r,c in q.items():
            if c<0: bb[r]=-c
        fv,st,c=flowlp(cb,zz,bb,TL); val=float(zz@np.array([c[cb.dr==j].sum() for j in range(len(R))])-bb@cb.S(c)[0]); o=dict(k=k,status=st,lp=float(fv),val=val,labels=cb.nv,edges=cb.M,pos=len(R),neg=int((bb>0).sum()),sec=round(time.time()-t,1))
        if val<-1e-3: o['graph']=[[int(a),int(b),float(x)] for a,b,x in zip(cb.eu,cb.ev,c) if x>1e-7]; o['tn']=[int(x) for x in cb.tn]; o['q']={int(r):c2 for r,c2 in q.items()}
    except Exception as e: o=dict(k=k,err=repr(e)[:200],sec=round(time.time()-t,1))
    open('../facets.jsonl','a').write(json.dumps(o)+'\\n'); print({a:b for a,b in o.items() if a not in('graph','q','tn')},f'at {time.time()-T0:.0f}s',flush=True); return o
if __name__=='__main__':
    J=[(i,'valid') for i in range(7,14)]+[(i,'minusbell') for i in range(7,14)]; L=os.environ.get('ONLY'); G=[(i,v) for v in range(6) for i in range(7)]; G=G[:int(L)] if L else G
    with mp.get_context('fork').Pool(os.cpu_count() or 4,maxtasksperchild=1) as P: A=P.map(job,J,chunksize=1); ok=all(('err' not in a) and ((a['lp']>-1e-6)==(a['k'][1]=='valid')) for a in A); print('CONTROLS OK',ok,flush=True); B=list(P.imap_unordered(job,G))
    good=[b for b in B if b.get('status')=='kOptimal']; neg=[b for b in good if b['lp']<-1e-5]; print('FINAL five-terminal cases',len(B),'solved',len(good),'NEGATIVE',len(neg),[b['k'] for b in neg],'lowest',min([b['lp'] for b in good],default=None),'unsolved',[b['k'] for b in B if b.get('status')!='kOptimal'],flush=True)
'''
open('facets_kaggle/push/run.py','w').write(M.replace('@@F@@',json.dumps(F)).replace('@@FL@@',FL).replace('@@C@@',json.dumps(C)))
json.dump({"id":"arhancanli12/qv-qg-facets-2212","title":"qv qg facets 2212","code_file":"run.py","language":"python","kernel_type":"script","is_private":True,"enable_gpu":True,"enable_tpu":False,"enable_internet":True,"dataset_sources":[],"competition_sources":[],"kernel_sources":[]},open('facets_kaggle/push/kernel-metadata.json','w'),indent=1)
