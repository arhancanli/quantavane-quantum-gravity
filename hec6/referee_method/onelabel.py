"""Hostile referee, part 4: is the one-label pricing test enough for a "no"? For a realisable S and V = the N+1 party labels, maximise the violation of a certificate on V
that extends to EVERY single further label z of Lab(S) separately (linear program in a, b, q_z = b p_z). A positive optimum = a certificate that no label kills although S is realisable."""
import sys,os,random; H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)),os.path.join(H,'method')]
import numpy as np, scipy.sparse as sp; from scipy.optimize import linprog; from fractions import Fraction; from attack import lab
rg=random.Random(5)
def star(w,N): t=sum(w); return [0]+[min(a,t-a) for a in (sum(w[i] for i in range(N) if J>>i&1) for J in range(1,1<<N))]
def test(S,N):
    q=(1<<N)-1; R=range(1,q+1); tt=[sum(1<<J for J in R if J>>i&1) for i in range(N)]+[0]; L=[z for z in lab(S,N) if z not in tt]; nz=len(L); nv=2*q+nz*q
    rows=[];rhs=[];side=lambda J,i: J>>i&1 if i<N else 0; it=[(i,j) for i in range(N+1) for j in range(i)]
    for i,j in it:                                       # pairs of party labels
        r=np.zeros(nv)
        for J in R:
            if side(J,i)!=side(J,j): r[J-1]-=1; r[q+J-1]+=1
        rows.append(r)
    for k,z in enumerate(L):
        for i in range(N+1):
            r=np.zeros(nv)
            for J in R:
                if (z>>J&1)!=side(J,i): r[J-1]-=1
                if side(J,i): r[q+J-1]+=1; r[2*q+k*q+J-1]-=1
                else: r[2*q+k*q+J-1]+=1
            rows.append(r)
        for J in R: r=np.zeros(nv); r[2*q+k*q+J-1]=1; r[q+J-1]=-1; rows.append(r)      # q <= b
    A=sp.csr_matrix(np.array(rows)); c=np.zeros(nv); c[:q]=S[1:]; c[q:2*q]=[-x for x in S[1:]]; eq=np.zeros((1,nv)); eq[0,:q]=1
    s=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=eq,b_eq=[1],bounds=(0,None),method='highs-ds')
    if s.status or -s.fun<1e-6: return nz,0,None
    x=s.x; m=x[x>1e-9].min()
    for f in range(1,200):                               # exact confirmation in integers
        y=np.rint(x*f/m).astype(np.int64)
        if abs(x*f/m-y).max()<1e-5 and (A@y<=0).all() and int(np.rint(c)@y)<0: return nz,-s.fun,(f,int(-np.rint(c)@y),{J:int(y[J-1]) for J in R if y[J-1]},{J:int(y[q+J-1]) for J in R if y[q+J-1]})
    return nz,-s.fun,'float only'
if __name__=='__main__':
    hits=0;n=0
    for N,T in ((3,20),(4,60)):
        for t in range(T):
            S=[0]*(1<<N); g=[]
            for _ in range(rg.randint(1,3)): w=[rg.choice((0,1,1,1,2)) for _ in range(N+1)]; g.append(w); S=[a+b for a,b in zip(S,star(w,N))]
            nz,v,ex=test(S,N); n+=1
            if v:
                hits+=1
                if hits<=3 or (ex and ex!='float only' and hits<12): print('N',N,'sum of stars',g,'S',S,'extra labels',nz,'violation',round(v,4),'exact',ex,flush=True)
    print('RESULT realisable vectors tried',n,'with a certificate that survives every single label',hits)
