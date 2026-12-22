"""number of vertex labels allowed for S' = S - g b_AB, for each choice of the purifier; also writes the target vector."""
import sys,subprocess,json
from cand import graph,vector
def target(sh,nu,nv,t,labs):
    N,ed,W=graph(sh,nu,nv,t,labs); S=vector(N,ed,t); full=(1<<(t+2))-1; g2=S[1]+S[full&~2]-S[full&~3]; P=t+1          # terminals 0..t+1; purifier = last
    F=(1<<P)-1; val=lambda m: S[m] if not m>>1&1 else S[full^m]                              # masks over parties 0..t
    T=[0]+[2*val(m)-(g2 if (m&1)!=(m>>1&1) else 0) for m in range(1,F+1)]; return T,P,g2,(N,ed)
def swap(S,N,o):
    F=(1<<N)-1; T=[0]*(F+1)
    for m in range(1,F+1): T[m]=S[(F&~m)|(1<<o)] if m>>o&1 else S[m]
    return T
if __name__=='__main__':
    T,N,g2,_=target(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]); json.dump(T,open(sys.argv[6],'w')); print('N',N,'2g',g2,'target (doubled) sum',sum(T))
    for o in range(N+1):
        W=T if o==N else swap(T,N,o); r=subprocess.run(['../ntypes',str(N),'8000'],input=' '.join(map(str,W[1:])),capture_output=True,text=True); print('purifier',o,'code',r.returncode,'labels',len(r.stdout.split()),flush=True)
