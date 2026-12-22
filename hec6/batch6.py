import sys,json,time; from multiprocessing import Pool; import rt; from inout import inout
def job(a):
    i,(cnt,gap,T,E)=a; st,W,Ty=rt.best_types(T,6,20000)
    if st!='ok': return i,cnt,gap,st,0
    d=inout(W,6,Ty,tlimit=900); return i,cnt,gap,d['status'],d['lo'],d['up'],round(d['sec'],1),T if d['status']!='realisable' else None
if __name__=='__main__':
    H=json.load(open(f'data/climb_{sys.argv[1]}.json')); H=[h for h in H if h[0]<10**6]; print('to decide',len(H),flush=True)
    with Pool(4) as P:
        for r in P.imap_unordered(job,list(enumerate(H))): print(*r,flush=True)
    print('DONE',time.strftime('%H:%M'))
