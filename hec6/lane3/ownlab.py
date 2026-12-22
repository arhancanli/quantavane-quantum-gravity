"""Own-vertex extraction LP on every irreducible dictator-labelled two-loop wedge (equal labels merged). usage: ownlab.py t topology maxn extra"""
import sys,os,subprocess,time,random; sys.path[:0]=['.','lane3']
from t4 import merged; from mv import move,fmt; from loops import theta
TOP={'theta333':theta((3,3,3)),'theta244':theta((2,4,4))}
t,top,mx,ex=int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
o=subprocess.run(['lane3/loops4_bin',str(t),'all','0','0',top],capture_output=True,text=True,env=dict(os.environ,DUMP='1',SMAX='1',HUB='2')).stdout
H=[tuple(map(int,l.split()[1:])) for l in o.splitlines() if l.startswith('HIT')]; random.Random(5).shuffle(H); seen={}; ok=bad=0; t0=time.time(); F=[]
for J in H[:mx]:
    n,W,lab=merged(TOP[top],J,t,ex); k=W.tobytes()+bytes([n])
    if k in seen: continue
    d,g,S,info=move(t+1,n,W); seen[k]=d is not None
    if d is None: bad+=1; F.append(J); print('own-vertex FAIL',t,top,J,'g',g,flush=True) if bad<=8 else None
    else: ok+=1
print('RESULT own-vertex',f't={t} {top} hits {len(H)} distinct graphs tested {len(seen)} extracted {ok} failed {bad} extra {ex} sec {time.time()-t0:.0f}',flush=True)
