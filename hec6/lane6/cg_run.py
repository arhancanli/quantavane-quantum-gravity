"""column generation on a stored target; exact check of a yes with exact39.check. usage: cg_run.py target.json seconds"""
import sys,json,time,pickle; sys.path.insert(0,'..'); import os; os.chdir(os.path.dirname(os.path.abspath(__file__))+'/..'); sys.path.insert(0,'.')
from colgen import colgen; T=json.load(open(sys.argv[1])); N=6; t=time.time()
import inspect; print(inspect.signature(colgen),flush=True)
kw={'tlimit':float(sys.argv[2])} if 'tlimit' in inspect.signature(colgen).parameters else {}
d=colgen(T,N,**kw); print({k:(v if not hasattr(v,'__len__') or isinstance(v,str) else len(v)) for k,v in d.items()} if isinstance(d,dict) else d,round(time.time()-t,1),'s',flush=True); pickle.dump(d,open(sys.argv[1]+'.pkl','wb'))
try:
    from exact39 import check; print('EXACT',check(T,d.get('sol',d)),flush=True)
except Exception as e: print('check:',type(e).__name__,e)
