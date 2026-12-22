import subprocess,sys,os
sys.path.insert(0,'.')
from common import *
def bymask(v): return [v[IDX[m]] for m in range(1,64)]
if __name__=='__main__':
    r=subprocess.run(['./types'],input=' '.join(map(str,bymask(RAYS[110]))),capture_output=True,text=True); print('no constraints:',r.stderr.strip(),'(expect 1422564)')
    for k,v in RAYS.items():
        O=orbit(v); best=None                 # the count depends on which party is called the purifier: try all 7 choices
        seen=set()
        for o in range(7):
            p=list(range(7)); p[o],p[6]=p[6],p[o]; w=np.array(v)[perm_index(p)].tolist()
            r=subprocess.run(['./types','c'],input=' '.join(map(str,bymask(w))),capture_output=True,text=True)
            n=len(r.stdout.split()); print(k,'purifier swap',o,r.stderr.strip())
            if best is None or n<best[0]: best=(n,o,w,r.stdout)
        open(f'data/types_{k}.txt','w').write(' '.join(map(str,best[2]))+'\n'+best[3]); print('  best',k,best[0],'swap',best[1],flush=True)
