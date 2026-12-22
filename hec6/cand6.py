import sys,itertools,pickle; from multiprocessing import Pool
from bellx import *; import rt
L='CDEFGO'
def ent(p,q):
    lab=[x for x in L if x!=q]; nm={'A':0,'B':1}; nm.update({x:i+2 for i,x in enumerate(lab)}); nm[q]=nm[p]; n,W=build(6,*G7,nm); S,_=entropies(6,n,W,cutmat(6,n)); return [int(round(x)) for x in S],lab
def job(a):
    p,q=a; S,lab=ent(p,q); I=S[1]+S[2]-S[3]; b=rt.bell(6,0,1); T=[2*x-I*y for x,y in zip(S,b)]; T=[x//2 for x in T] if all(x%2==0 for x in T) else T
    st,W,Ty=rt.best_types(T,6,20000); 
    if st!='ok': return p+q,st,None,T
    d=rt.lp(W,6,Ty,tlimit=95) if len(Ty)<900 else dict(status='skipped',types=len(Ty)); return p+q,{k:d.get(k) for k in('status','obj','it','types','edges','sec')},d,T
if __name__=='__main__':
    with Pool(4) as P:
        for o in P.imap_unordered(job,[('D','F'),('D','G'),('E','F'),('E','G')]): print(o[0],o[1],flush=True); pickle.dump(o,open(f'data/cand_{o[0]}.pkl','wb'))
