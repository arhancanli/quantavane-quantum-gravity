"""emptied published facets, one small LP each; resumes from emptied.jsonl. usage: alljobs.py seconds [maxedges]"""
import sys,os,json,resource; sys.path.insert(0,'kaggle'); from run import *; import run
run.NW=1; FN='emptied.jsonl'; done={(r['facet'],r['v']) for r in map(json.loads,open(FN))} if os.path.exists(FN) else set(); t0=time.time(); me=int(sys.argv[2]) if len(sys.argv)>2 else 9000
def log(**d): open(FN,'a').write(json.dumps(d,default=lambda o:o.item())+'\n'); print({k:(round(v,6) if isinstance(v,float) else v) for k,v in d.items() if k not in('G','ev')},resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,'MB',flush=True)
sz=[]
for k,(i,v) in enumerate(JOBS):
    if (i,v) in done: continue
    q={int(r):c for r,c in FAC[i]}; n=6 if v is None else 5; q=bellpart(q if v is None else empty(q,6,v),n); cb=GenCube(n,[r for r,c in q.items() if c>0],20000)
    if cb.M*sum(c<0 for c in q.values())<=me*28: sz.append((v is not None,cb.M,k))
sz.sort(key=lambda s:s[1]); print('to do',len(sz),flush=True)
for _,M,k in sz:
    if time.time()-t0>float(sys.argv[1]): break
    facetjob(k,log,600)
