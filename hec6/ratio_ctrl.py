"""Detector control: Ju-Czech graph contracted to the cube of its own min cuts for the four positive regions and AB."""
import sys; import numpy as np; from bellx import *; from seesaw import Prob; from ratio import extract,worst,descend
def to_cube(N,n,W,regions,labels_of,m=4,which=0):
    I=cutmat(N,n); S,arg=entropies(N,n,W,I); sides=[]
    for r in regions:                                       # r: mask over first N terminals; choose smallest or largest minimiser
        t=np.array([r>>i&1 for i in range(N)]+[0]); k=n-N-1; best=None; w=W.astype(float)
        X=np.concatenate([np.tile(t,(len(I),1)),I],1).astype(float); cost=((X@w)*(1-X)).sum(1); z=np.nonzero(np.abs(cost-cost.min())<1e-6)[0]; pick=min(z,key=lambda a:I[a].sum()) if which==0 else max(z,key=lambda a:I[a].sum()); sides.append(X[pick].astype(int))
    lab=np.array(sides).T@(1<<np.arange(len(regions))); return lab,S
def cube_weights(p,W,lab):
    c=np.zeros(p.M); ix={(int(a),int(b)):i for i,(a,b,_) in enumerate(p.E)}
    for u in range(len(lab)):
        for v in range(u+1,len(lab)):
            if W[u,v]>0 and lab[u]!=lab[v]:
                x=int(lab[u]); 
                for i in range(p.m,-1,-1):                       # any shortest cube path; leave or enter K first
                    if (x^int(lab[v]))>>i&1: y=x^(1<<i); c[ix[(min(x,y),max(x,y))]]+=W[u,v]; x=y
    return c
if __name__=='__main__':
    nm=dict(zip('ABCDEFGO',range(8))); n,W=build(7,*G7,nm); M=lambda s:sum(1<<nm[q] for q in s); comp=lambda s:''.join(q for q in 'ABCDEFGO' if q not in s)
    regs=[M('ACDE'),None,None,M('ACFG')]; R=['ACDE',comp('BCDF'),comp('BCEG'),'ACFG']; print(R)
    # regions containing O must be written through the complement: cut side flips
    def side(r): return (M(r),False) if 'O' not in r else (M(comp(r)),True)
    lab=np.zeros(n,int)
    for which in (0,1):
        cols=[]
        for r in R+['AB']:
            m,fl=side(r); l,S=to_cube(7,n,W,[m],None,which=which); cols.append(1-l if fl else l)
        lab=np.array(cols).T@(1<<np.arange(5)); T=[int(lab[i]) for i in range(8)]; print('labels A,B',T[:2],'others',T[2:]); p=Prob([t for t in T[2:]]); 
        c=cube_weights(p,W,lab); r=extract(p,c); print('which',which,'rho',r and round(float(r[0]),4),'g',r and r[3])
        if r: v,c2=worst(p,r[1],r[2]); r2=extract(p,c2); print('  after one step',round(float(v),4),r2 and round(float(r2[0]),4))
