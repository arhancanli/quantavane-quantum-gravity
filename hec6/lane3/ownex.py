"""As ownlab.py, but each verdict is checked: success = rational weights re-verified in integers over ALL cuts; failure = LP slack > 0 (float) with cuts listed.
usage: ownex.py t topology maxn"""
import sys,os,subprocess,time,random; sys.path[:0]=['.','lane3']
import numpy as np
from t4 import merged; from loops import theta; from bellx import cutmat,entropies
from scipy.optimize import linprog
TOP={'theta333':theta((3,3,3)),'theta244':theta((2,4,4)),'theta155':theta((1,5,5))}
def solve(N,n,W,maxit=80,pick=0):
    I=cutmat(N,n).astype(np.int64); q=(1<<N)-1; P=np.array([(i,j) for i in range(n) for j in range(i+1,n)]); M=len(P); a=np.arange(q+1)
    T0=((a[:,None]>>np.arange(N))&1).astype(np.int64); full=lambda m,j: np.concatenate([T0[m],[0],I[j]])
    def ent(V):                                        # exact integer min cuts by enumeration
        t=N+1; tt,ti,ii=V[:t,:t],V[:t,t:],V[t:,t:]; qd=I@ii.sum(1)-((I@ii)*I).sum(1); S=np.zeros(q+1,np.int64); arg=np.zeros(q+1,np.int64)
        for m in range(1,q+1):
            x=np.append(T0[m],0); c=qd+int(x@ti.sum(1))+I@ti.sum(0)-2*(I@(x@ti))+int(x@tt@(1-x)); arg[m]=c.argmin(); S[m]=c[arg[m]]
        return S,arg
    Wi=np.rint(W).astype(np.int64); S,arg=ent(Wi)
    if pick:                                           # another choice of min cuts: perturb every weight a little, keep only cuts that are tight for W
        rr=np.random.default_rng(pick); K=10**6; E=(Wi>0); eps=np.triu(rr.integers(0,1000,Wi.shape),1); eps=(eps+eps.T)*(E if pick%2 else 1); _,arg=ent(Wi*K+eps)
    g2=int(S[1]+S[2]-S[3]); sep=(a&1)!=(a>>1&1); T2=2*S-g2*sep          # target times 2
    if g2<=0: return 'g<=0',g2,None
    row=lambda m,j: (full(m,j)[P[:,0]]!=full(m,j)[P[:,1]]).astype(float); U=np.array([row(m,arg[m]) for m in range(1,q+1)]); cuts={(m,int(arg[m])) for m in range(1,q+1)}; rg=np.random.default_rng(0)
    for it in range(maxit):
        L=sorted(cuts); A=np.vstack([np.hstack([U,np.zeros((q,1))]),np.hstack([-np.array([row(m,j) for m,j in L]),-np.ones((len(L),1))])]); b=np.concatenate([T2[1:]/2,-np.array([T2[m]/2 for m,_ in L])])
        r=linprog(np.append(1e-6*rg.random(M),1.0),A_ub=A,b_ub=b,bounds=(0,None),method='highs-ds')
        if r.x is None: return 'LPfail',g2,r.message
        w,t=r.x[:M],r.x[M]
        if t>1e-5: return 'no',g2,t
        for D in (1,2,3,4,5,6,8,10,12,24,30,60,120,420,840):
            z=np.rint(w*D)
            if np.abs(w*D-z).max()<1e-4: break
        else: D=100000; z=np.rint(w*D)
        V=np.zeros((n,n),np.int64); V[P[:,0],P[:,1]]=z; V[P[:,1],P[:,0]]=z; S2,a2=ent(V)
        if (2*S2==D*T2).all(): return 'yes',g2,(D,V)
        new={(m,int(a2[m])) for m in range(1,q+1) if 2*S2[m]<D*T2[m]}-cuts
        if not new: return 'unclear',g2,D
        cuts|=new
    return 'maxit',g2,None
if __name__=='__main__':
    t,top,mx=int(sys.argv[1]),sys.argv[2],int(sys.argv[3]); one=[tuple(map(int,a.split(','))) for a in sys.argv[4:]]
    if not one:
        o=subprocess.run(['lane3/loops4_bin',str(t),'all','0','0',top],capture_output=True,text=True,env=dict(os.environ,DUMP='1',SMAX='1',HUB='2')).stdout
        one=[tuple(map(int,l.split()[1:])) for l in o.splitlines() if l.startswith('HIT')]; random.Random(5).shuffle(one)
    st={}; seen=set(); t0=time.time()
    for J in one[:mx]:
        n,W,lab=merged(TOP[top],J,t); k=W.tobytes()
        if k in seen: continue
        seen.add(k); v,g2,x=solve(t+1,n,W)
        for pk in range(1,25):
            if v!='no': break
            v,g2,x=solve(t+1,n,W,pick=pk)
        tries=0 if v=='no' else 1; st[v]=st.get(v,0)+1
        if v!='yes' and st[v]<=12: print(v,'t',t,top,J,'terminals used',len(set(J)),'2g',g2,'slack',x,flush=True)
    print('RESULT exact-check',f't={t} {top} list {len(one)} distinct {len(seen)}',st,f'sec {time.time()-t0:.0f}',flush=True)
