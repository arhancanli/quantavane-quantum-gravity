import sys,random; sys.path.insert(0,'.')
from rt import *
from multiprocessing import Pool
P=__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
def job(a):
    i,S=a; I=S[1]+S[2]-S[3]; b=bell(7,0,1); T=[2*x-I*y for x,y in zip(S,b)]
    st,W,Ty=best_types(S,7,4000); st2,W2,Ty2=best_types(T,7,4000)
    o=[i,I,st if Ty is None else len(Ty),st2 if Ty2 is None else len(Ty2)]
    if Ty and len(Ty)<=260: d=lp(W,7,Ty,tlimit=40); o.append(('S',d['status'],round(d['sec'],1)))
    if Ty2 and len(Ty2)<=600: d=lp(W2,7,Ty2,tlimit=40); o.append(('S-Bell',d['status'],round(d['obj'],3),round(d['sec'],1)))
    return o
if __name__=='__main__':
    L=open(P).read().split('\n')[1:]; L=[l for l in L if l]; print(len(L)); random.seed(1); idx=[0,1]+random.sample(range(len(L)),16)
    with Pool(6) as Q:
        for o in Q.imap_unordered(job,[(i,[0]+list(map(int,L[i].split(',')))) for i in idx]): print(o,flush=True)
