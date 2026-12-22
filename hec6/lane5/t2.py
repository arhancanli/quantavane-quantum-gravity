"""Machinery check on G7 (bellx): grown regions from a random first region; then K4 patterns alone; t=5 merges for timing."""
import sys; sys.path.insert(0,'..'); from pc import *; from bellx import build,G7
def gr(n,W,N): i,j=np.nonzero(np.triu(W)); w=W[i,j].astype(float); return n,i,j,w*NORM/w.sum(),list(range(N+1))
def k4pats():                                       # 30 four-region patterns on 6 terminals: every pair of regions shares exactly one terminal
    out=[]; tr=[sum(1<<i for i in q) for q in itertools.combinations(range(6),3)]; pc=lambda x:bin(x).count('1')
    for q in itertools.combinations(tr,4):
        if all(pc(a&b)==1 for a,b in itertools.combinations(q,2)): out.append(list(q))
    return out
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); K=k4pats(); print('k4 patterns',len(K)); n,W=build(7,*G7,dict(zip('ABCDEFGO',range(8)))); G=gr(n,W,7)
    for k in range(3):
        t=time.time(); info=[]; r=decide(G,6,None,0,[int(rng.integers(64)) for _ in range(1)],rng,grow=14,info=info); z=r[3]; print('G7 grown: h',round(r[0],4),r[6],'support',[format(r[1].P[i],'06b') for i in range(r[1].m) if z[i]>1e-7],f'{time.time()-t:.1f}s',info,flush=True)
    t=time.time(); hs=[]
    for q in K: hs.append(round(decide(G,6,None,0,q,rng,grow=0)[0],4))
    print('G7 on K4 patterns: min h',min(hs),'number failing',sum(h<-TOL for h in hs),f'{time.time()-t:.1f}s',flush=True)
    r=min((decide(G,6,None,0,q,rng,grow=0) for q in K),key=lambda r:r[0]); h,cb,c,zz,bb,ac,_=r; t=time.time(); d=cb.worst(zz,bb,None,0,ac); print('worst: its',cb.its,'violation',round(float(zz@cb.D(d)-bb@cb.S(d)[0]),4),f'{time.time()-t:.1f}s')
