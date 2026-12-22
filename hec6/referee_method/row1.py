"""Own recheck of METHOD.md section 4 illustration and of the row 1 target. Chunked, small memory."""
import sys,os,json,itertools; H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)),os.path.join(H,'method')]
import numpy as np; from attack import frame, sat
P=__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
c=json.load(open(os.path.join(H,'method','cert_row1_minus_bell.json'))); T=c['target']; o=c['purifier']; W=frame(T,7,o); F=127
fr=open(P); head=fr.readline(); print('header',head[:90].strip(),'...',head[-60:].strip())
bell=[0]+[int((m&1)!=(m>>1&1)) for m in range(1,128)]
idx=frame(list(range(128)),7,o); e=np.zeros(128,np.int64); q=e.copy(); q0=e.copy()
for J,a in c['alpha'].items(): e[idx[int(J)]]+=a
for J,b,_ in c['cuts']: e[idx[J]]-=b
QW=sat(W,7); QT=sat(T,7)
for Q,vec,ix in ((QW,q,idx),(QT,q0,list(range(128)))):
    for J,K in Q:
        vec[ix[J]]+=1; vec[ix[K]]+=1; vec[ix[J|K]]-=1
        if J&K: vec[ix[J&K]]-=1
t=np.array(T); print('S: e',int(t@e),'q',int(t@q),'q in target frame',int(t@q0),'| saturated pairs, certificate frame',len(QW),'target frame',len(QT))
n=neg=onface=face=0; M=0; face0=neg0=0; match=[]
while True:
    L=list(itertools.islice(fr,10000))
    if not L: break
    R=np.array([[0]+[int(x) for x in l.split(',')] for l in L if l.strip()],dtype=np.int64); E=R@e; Q=R@q; Q0=R@q0
    for i in range(len(R)):
        if n+i<4 or n+i>199997:
            r=R[i].tolist(); g=r[1]+r[2]-r[3]
            if [2*x-g*y for x,y in zip(r,bell)]==T: match.append(('data line',n+i+1,'Bell weight',g/2))
    n+=len(R); neg+=int((E<0).sum()); face+=int((Q==0).sum()); onface+=int(((Q==0)&(E<0)).sum()); assert Q.min()>=0
    face0+=int((Q0==0).sum()); neg0+=int(((Q0==0)&(E<0)).sum())
    k=(E<0)&(Q>0); M=max([M]+(-E[k]/Q[k]).tolist())
print('RESULT rays',n,'e<0',neg,'| on the face q=0',face,'with e<0',onface,'| least M on the list',round(M,2),'| on the target-frame face',face0,'with e<0',neg0,'| target is',match)
