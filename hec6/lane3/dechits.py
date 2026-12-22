"""Decide S-g*b_AB (all vertex types, rt.decide) for fully blocked two-loop wedges. usage: dechits.py t topology seconds typelimit [dictators]"""
import sys,os,subprocess,time,random,json; sys.path[:0]=['.','lane3','..']; import numpy as np
from loops import theta,eight,dumb
from scipy.sparse import csr_matrix; from scipy.sparse.csgraph import maximum_flow
import rt
TOP={'theta222':theta((2,2,2)),'theta224':theta((2,2,4)),'theta244':theta((2,4,4)),'theta133':theta((1,3,3)),'theta333':theta((3,3,3)),'theta135':theta((1,3,5)),'eight44':eight(4,4),'dumb441':dumb(4,4,1)}
def graph(top,J,t):                                    # vertex order: A,B,terminals (last = purifier), nodes, hubs; integer weights
    sd,E=TOP[top]; b=t+2; n=b+len(sd); ed=[]; d=[sum(x in e for e in E) for x in range(len(sd))]
    for x,y in E: ed.append((b+x,b+y,1))
    for x,s in enumerate(sd):
        if d[x]>1: ed.append((s,b+x,d[x]-1))
        T=[k for k in range(t) if J[x]>>k&1]
        if len(T)==1: ed.append((2+T[0],b+x,1))
        else: ed.append((n,b+x,1)); ed+=[(2+k,n,1) for k in T]; n+=1
    return n,ed
def ent(n,ed,N):
    W=np.zeros((n+2,n+2),np.int32)
    for i,j,w in ed: W[i,j]+=w; W[j,i]+=w
    S=[0]*(1<<N)
    for m in range(1,1<<N):
        C=W.copy()
        for i in range(N+1):
            if i<N and m>>i&1: C[n,i]=10**6
            else: C[i,n+1]=10**6
        S[m]=int(maximum_flow(csr_matrix(C),n,n+1).flow_value)
    return S
def exact(U,r):                                        # integer re-check of a 'realisable' answer
    T,E,w,tid=r['T'],r['E'],r['w'],r['tid']; S=r['S']; n=len(T)
    for D in (1,2,3,4,6,8,12,24,60,120):
        z=np.rint(w*D)
        if np.abs(w*D-z).max()<2e-3: return D,ent2(n,[(E[i][0],E[i][1],int(z[i])) for i in np.nonzero(z)[0]],tid,r['N'])==[D*x for x in S]
    return None
def ent2(n,ed,tid,N):
    perm=list(tid)+[v for v in range(n) if v not in tid]; pos={v:i for i,v in enumerate(perm)}; return ent(n,[(pos[i],pos[j],w) for i,j,w in ed],N)
if __name__=='__main__':
    t=int(sys.argv[1]); top=sys.argv[2]; secs=float(sys.argv[3]); lim=int(sys.argv[4]); N=t+1
    o=subprocess.run([os.path.dirname(os.path.abspath(__file__))+'/loops2_bin',str(t),'climb','4',sys.argv[5] if len(sys.argv)>5 else '1',top],capture_output=True,text=True,env=dict(os.environ,DUMP='100000',HUB='2')).stdout
    H=[list(map(int,l.split()[3:])) for l in o.splitlines() if l.startswith('HIT')]; random.Random(3).shuffle(H); t0=time.time(); st={}; bad=[]
    for J in H:
        if time.time()-t0>secs: break
        n,ed=graph(top,J,t); S=ent(n,ed,N); g2=S[1]+S[2]-S[3]
        if g2<=0: st['g0']=st.get('g0',0)+1; continue
        U=[0]+[2*S[m]-(g2 if (m&1)!=(m>>1&1) else 0) for m in range(1,1<<N)]
        r=rt.decide(U,N,limit=lim,tlimit=25); k=r['status']
        if k=='realisable': x=exact(U,r); k+=' exact' if x and x[1] else ' (not rationalised)'
        if k=='not': bad.append((J,round(r['obj'],4),r['types'])); print('NOT REALISABLE',t,top,J,'2g',g2,'obj',r['obj'],'types',r['types'],flush=True)
        st[k]=st.get(k,0)+1
        if len(bad)>=6: break
    print('RESULT',f't={t} {top} hits listed {len(H)}',st,f'{time.time()-t0:.0f}s',flush=True)
