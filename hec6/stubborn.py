"""Longer runs on the merge-hunt targets that timed out. Exact check on success; 'not' only with the complete type set."""
import json,sys,time,pickle; from multiprocessing import Pool; from colgen import colgen; from exact39 import check
def job(a):
    i,U,ty=a; best=None
    for seed in (1,2,3):
        d=colgen(U,6,add=16,tlimit=300,limit=6000,zmax=400,seed=seed); r=check(U,d['sol']) if d['status']=='realisable' else None
        if d['status'] in('realisable','not','SSA'): return i,ty,d['status'],d.get('used'),d.get('rounds'),round(d.get('sec',0)),r,d.get('lo'),U
    return i,ty,d['status'],d.get('used'),d.get('rounds'),round(d.get('sec',0)),None,None,U
if __name__=='__main__':
    B=[b for f in ('1000','2000') for b in json.load(open(f'data/merge_unsettled_{f}.json'))]; seen={}; 
    for b in B: seen.setdefault(tuple(b[3]),b)
    J=sorted(((b[1] or 10**6,list(k)) for k,b in seen.items())); print('targets',len(J),flush=True); left=[]
    with Pool(2) as P:
        for r in P.imap_unordered(job,[(i,U,t) for i,(t,U) in enumerate(J)]):
            print(*r[:8],flush=True); left+=[] if r[6] else [r]
    json.dump([(x[2],x[1],x[8]) for x in left],open('data/stubborn_left.json','w')); print('DONE unsettled or not realisable:',len(left),time.strftime('%H:%M'),flush=True)
