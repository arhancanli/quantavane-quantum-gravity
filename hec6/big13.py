"""The hill-climb targets with more than 400 vertex types, smallest first. argv: 'size' or 'run'."""
import sys,json,time; import rt; from inout import inout; from multiprocessing import Pool
def size(a): i,h=a; st,W,Ty=rt.best_types(h[2],6,20000); return (len(Ty) if Ty else -1),i,h[1],W,Ty
def job(a): n,i,gap,W,Ty=a; d=inout(W,6,Ty,tlimit=5400); return i,n,gap,d['status'],d['lo'],d['up'],d['it'],round(d['sec'])
if __name__=='__main__':
    H=json.load(open('data/climb_1.json')); B=[(i,h) for i,h in enumerate(H) if h[0]>=10**6]
    with Pool(2) as P:
        S=sorted(P.map(size,B),key=lambda s:s[0]); print('targets',len(S),'type counts',[s[0] for s in S],flush=True)
        if sys.argv[1]=='run':
            for r in P.imap_unordered(job,[s for s in S if s[0]>0]): print(*r,flush=True)
            print('DONE',time.strftime('%H:%M'),flush=True)
