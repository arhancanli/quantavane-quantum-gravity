"""assemble kaggle/run.py (self-contained: C++ source, engine, hunt, blind library, published region patterns, one published graph)"""
import json,pickle,glob,sys; sys.path[:0]=['..','../../lcc']; import numpy as np
from t1 import facets; from bellx import build,G7
E=[(v,v|1<<i) for v in range(32) for i in range(5) if not v>>i&1]; LIB=[]
for f in sorted(glob.glob('../lane2/lib_*.pkl')):
    for c,W,_ in pickle.load(open(f,'rb')): k=np.nonzero(c>1e-12)[0]; LIB.append([[E[e][0] for e in k],[E[e][1] for e in k],[round(float(c[e]),7) for e in k],[int(x) for x in W]])
PUB=[[int(r) for r,c in q.items() if r<64 and c>0] for q in facets()]; n,W=build(7,*G7,dict(zip('ABCDEFGO',range(8)))); i,j=np.nonzero(np.triu(W)); G=[n,i.tolist(),j.tolist(),[float(x) for x in W[i,j]],list(range(8))]
from hunt import K4; PUBG=[[G,K4[k]] for k in range(30)]
src='''"""Search for min-cut vectors of graphs whose Bell part cannot be subtracted: six-terminal control first, then five terminals. Output: out_*.jsonl"""
import os
for k_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k_]='1'
import subprocess,sys,time,json
try: import highspy
except ImportError: subprocess.run([sys.executable,'-m','pip','install','-q','highspy'],check=True)
CPP=r"""'''+open('mc.cpp').read()+'''"""
if not os.path.exists('mc_built.so'): open('mc_k.cpp','w').write(CPP); subprocess.run(['g++','-O3','-march=native','-shared','-fPIC','-o','mc_built.so','mc_k.cpp'],check=True)
'''+open('pc.py').read().replace("os.path.join(HERE,'libmc.dylib')","os.path.abspath('mc_built.so')").replace('CMAX=4;','CMAX=5;')+'\n'+open('genc.py').read().replace('from pc import *','')+'\n'+open('khunt.py').read()+'\nLIBR=json.loads("""'+json.dumps(LIB,separators=(',',':'))+'""")\nPUB='+json.dumps(PUB)+'\nFAC='+json.dumps([[[int(r),int(c)] for r,c in q.items()] for q in facets()])+'\nJOBS=[(0,None),(3,None)]+[(i,v) for v in (0,5,4,3,1,2) for i in range(7)]+[(i,None) for i in (1,2,4,5,6)]\nPUBG=json.loads("""'+json.dumps(PUBG,separators=(',',':'))+'''""")
TPU=__TPU__; QUICK=os.environ.get('QUICK'); NW=1 if QUICK else (max(4,min((os.cpu_count() or 4)-8,200)) if TPU else (os.cpu_count() or 4)); T0=time.time()
if __name__=='__main__':
    seed=int(os.environ.get('SEED','2212')); tctl,ttot,LIM=(12,float(QUICK),30) if QUICK else ((1500,8100,300) if TPU else (4500,19800,420))
    if QUICK: worker(0,seed,tctl,ttot,LIM); print(summary('RESULT'))
    else:
        import multiprocessing as mp; ps=[mp.get_context('fork').Process(target=worker,args=(w,seed,tctl,ttot,LIM)) for w in range(NW)]; [p.start() for p in ps]; last=0
        while any(p.is_alive() for p in ps) and time.time()-T0<ttot+(600 if TPU else 900):
            time.sleep(20)
            if time.time()-last>300: last=time.time(); print(summary('PROGRESS'),flush=True)
        [p.terminate() for p in ps]; print(summary('RESULT'),flush=True)
'''
os_=__import__('os'); os_.makedirs('kaggle/tpu',exist_ok=True); os_.makedirs('kaggle/full',exist_ok=True); open('kaggle/run.py','w').write(src.replace('__TPU__','False')); open('kaggle/full/run.py','w').write(src.replace('__TPU__','False')); open('kaggle/tpu/run.py','w').write(src.replace('__TPU__','True')); print('run.py',len(src),'library',len(LIB),'PUBG',len(PUBG))
