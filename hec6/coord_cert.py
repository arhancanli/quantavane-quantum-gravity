"""Coordinator's check of the row 1 certificate, from METHOD.md's definition only: labels from ntypes.cpp (a third enumeration), numpy integers."""
import json,sys,subprocess; import numpy as np; sys.path.insert(0,__import__('os').environ['QG_ROOT']+'/hec6'); import rt
c=json.load(open(__import__('os').environ['QG_ROOT']+'/hec6/method/cert_row1_minus_bell.json')); N=c['N']; F=(1<<N)-1
L=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt').read().split('\n')[2]; S=[0]+list(map(int,L.split(','))); g=S[1]+S[2]-S[3]; T=[2*x-g*y for x,y in zip(S,rt.bell(7,0,1))]; d=int(np.gcd.reduce(T)); T=[x//d for x in T]
tgt=c.get('target') or c.get('S'); o=c.get('purifier',c.get('o',N)); tgt=[0]+tgt if len(tgt)==F else tgt; r=[a/b for a,b in zip(tgt[1:],T[1:]) if b]; print('target proportional to row 1 minus Bell:',max(r)==min(r),'factor',r[0],'purifier',o)
W=tgt if o==N else rt.swap_purifier(tgt,N,o); st,Ty=rt.types(W,N,100000); print('labels',len(Ty))
al=c.get('alpha') or c.get('a'); al={int(k):int(v) for k,v in (al.items() if isinstance(al,dict) else al)}
X=np.array([[t>>J&1 for J in range(F+1)] for t in Ty],dtype=np.int64); ix={t:i for i,t in enumerate(Ty)}; A=np.array([al.get(J,0) for J in range(F+1)],dtype=np.int64); assert (A>=0).all()
term=[ix[sum(1<<J for J in range(1,F+1) if J>>i&1)] for i in range(N)]+[ix[0]]
lhs=(X*A); D=np.zeros((len(Ty),len(Ty)),np.int64)
for J in range(1,F+1):
    if A[J]: D+=A[J]*(X[:,None,J]!=X[None,:,J])
cuts=c.get('cuts'); rhs=0; R=np.zeros_like(D); bad=0
lab=[int(x,16) if isinstance(x,str) else int(x) for x in c['labels']] if 'labels' in c else None
for cu in cuts:
    J,b,side=(cu['J'],cu['b'],cu['side']) if isinstance(cu,dict) else cu
    if isinstance(side,str): m=int(side,16) if not set(side)<={'0','1'} or len(side)!=len(Ty) else None; z=[int(q) for q in side] if m is None else [m>>i&1 for i in range(len(Ty))]
    else: z=[0]*len(Ty); [z.__setitem__(i,1) for i in side]
    if lab: v=np.zeros(len(Ty),np.int64); [v.__setitem__(ix[l],q) for l,q in zip(lab,z)]
    else: v=np.array(z)
    b=int(b); assert b>=0; bad+=any(v[term[i]]!=((J>>i&1) if i<N else 0) for i in range(N+1)); R+=b*(v[:,None]!=v[None,:]); rhs+=b*W[J]
print('cuts',len(cuts),'wrong boundary',bad,'contraction holds on all pairs',bool((D>=R).all()),'left',int(sum(A[J]*W[J] for J in range(1,F+1))),'right',rhs,'violated:',sum(A[J]*W[J] for J in range(1,F+1))<rhs)
