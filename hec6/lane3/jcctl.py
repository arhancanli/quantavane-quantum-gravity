import sys,time; sys.path[:0]=['.','lane3','..']
from dechits import graph,ent,exact; import rt
def dec(top,J,t,lim=3000,tl=100):
    N=t+1; n,ed=graph(top,J,t); S=ent(n,ed,N); g2=S[1]+S[2]-S[3]; U=[0]+[2*S[m]-(g2 if (m&1)!=(m>>1&1) else 0) for m in range(1,1<<N)]; t0=time.time(); r=rt.decide(U,N,limit=lim,tlimit=tl)
    return g2,r['status'],r.get('obj'),r.get('types'),(exact(U,r) if r['status']=='realisable' else None),round(time.time()-t0,1)
if __name__=='__main__':
    print('Ju-Czech as balanced theta244, t=6:',dec('theta244',[38,56,32,2,1,8,4,1,16],6),flush=True)
