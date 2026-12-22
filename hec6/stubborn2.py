import json,sys,time; from multiprocessing import Pool; from colgen2 import colgen2; from exact39 import check
def job(a):
    i,U,ty,sec=a; d=colgen2(U,6,tlimit=sec,limit=20000,seed=i); r=check(U,d['sol']) if d['status']=='realisable' else None
    return i,ty,d['status'],d.get('used'),d.get('rounds'),round(d.get('sec',0)),r,d.get('lo'),U
def main(files,procs,sec,out):
    seen={}
    for f in files:
        for b in json.load(open(f)): seen.setdefault(tuple(b[3]),b)
    J=sorted((b[1] or 10**6,list(k)) for k,b in seen.items()); print('targets',len(J),flush=True); left=[]; res=[]
    with Pool(procs) as P:
        for r in P.imap_unordered(job,[(i,U,t,sec) for i,(t,U) in enumerate(J)]):
            print(*r[:8],flush=True); res.append(r)
            if not r[6]: left.append((r[2],r[1],r[3],r[8]))
            json.dump(left,open(out,'w'))
    print('DONE exact',sum(bool(r[6]) for r in res),'of',len(res),'left',len(left),time.strftime('%H:%M'),flush=True)
if __name__=='__main__': main(['data/merge_unsettled_1000.json','data/merge_unsettled_2000.json'],2,1200,'data/stubborn2_left.json')
