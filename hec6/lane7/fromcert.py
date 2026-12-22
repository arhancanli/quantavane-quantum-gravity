"""PURE: descent from every certified 4-cube failure of lane 4 (t=8, N=4..7). Control inside: one extra random label is added first and must be removable. usage: seed secs kicks"""
from walk import *
import glob
from collections import Counter
rng=np.random.default_rng(int(sys.argv[1])); secs=float(sys.argv[2]); kicks=int(sys.argv[3]); t0=time.time(); left=lambda: time.time()-t0<secs
J=lambda v: json.loads(v) if isinstance(v,str) else v
import json
fs=[f for f in sorted(glob.glob('../lane4/cert_[4567]_*.json')) if json.load(open(f))['m']==4]; rng.shuffle(fs); D=Counter(); classes=Counter(); fail7=[]; done=0; chk=0
for f in fs:
    if not left(): break
    d=json.load(open(f)); labs=J(d['labels']); C=Cube(4,labs); c=np.zeros(C.E); ix={(x,y):i for i,(x,y,_) in enumerate(C.ed)}
    for x,y,v in J(d['edges']): c[ix[(min(x,y),max(x,y))]]+=v
    w=np.array(J(d['w']),float); F,U,g,q=C.test(c,w)
    if q is None or q[0]<1e-6: D['cert not failing']+=1; continue
    chk+=1; classes[canon(4,labs)]+=1; z0,P0=q[1],q[2]
    # control: add one label, find a failure on 9 labels from a perturbed dual, then remove it again
    new=[x for x in range(1,15) if x not in labs]; a=int(rng.choice(new)); C9=Cube(4,labs+[a]); P9=np.zeros((C9.NZ,16)); 
    for Z in range(C.NZ): P9[Z|(256 if P0[Z][a]*2>P0[Z][15] else 0)]+=P0[Z]
    b=attempt(C9,z0,P9,rng,2)
    if b: D['added 9th kept failing']+=1; r=attempt(Cube(4,labs),b[4],proj(b[5],9,8),rng,2); D['added 9th removed',bool(r)]+=1
    for k in rng.permutation(8):
        if not left(): break
        nl=labs[:k]+labs[k+1:]; b=attempt(Cube(4,nl),z0,proj(P0,8,k),rng,kicks); D['drop to 7',bool(b)]+=1
        if b: fail7.append((canon(4,nl),round(b[0],4),round(b[3],4))); pickle.dump((4,nl)+b,open('seven_%d.pkl'%len(fail7),'wb'))
    done+=1
print('RESULT certs re-found failing',chk,'done',done,'label classes',len(classes),dict(D),'secs',round(time.time()-t0)); print('failures with 7:',fail7[:10])
for k,v in classes.items(): print([format(x,'04b') for x in k],v)
