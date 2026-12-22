"""Driver without numpy (small memory). usage: cegar2.py shape nu nv t hubs maxbad extend seconds [stop after k infeasible]"""
import sys,time,itertools,subprocess
from pysat.solvers import Solver
sh,nu,nv,t,hubs,mb,ext,secs=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],sys.argv[6],sys.argv[7],float(sys.argv[8]); stop=int(sys.argv[9]) if len(sys.argv)>9 else 1
n=nu+nv; Q=1<<n; txt=open(f'shape{sh}.txt').read().strip(); e=list(map(int,txt.split())); E={(e[i],nu+e[i+1]) for i in range(0,len(e),2)}
srv=subprocess.Popen(['./lpsrv',str(nu),str(nv),txt,hubs,mb],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); print(sh,'t',t,srv.stdout.readline().strip(),flush=True)
H=1<<(t-1); FT=(1<<t)-1; lit=lambda i,X: -(i*H+(FT^X)+1) if X>>(t-1)&1 else i*H+X+1
adj=lambda p:{(min(p[a],p[b]),max(p[a],p[b])) for a,b in E}; perm=[]
for keep in (0,1):
    if keep and nu!=nv: continue
    for pu in itertools.permutations(range(nu)):
        for pv in itertools.permutations(range(nv)):
            p=[(nu+pu[i] if keep else pu[i]) for i in range(nu)]+[(pv[i] if keep else nu+pv[i]) for i in range(nv)]
            if adj(p)==E: perm.append([sum((o>>i&1)<<p[i] for i in range(n))^(Q-1 if keep else 0) for o in range(Q)])
s=Solver('cadical153'); nvr=n*H; z={}
for i in range(n):
    s.add_clause([-lit(i,0)])
    for X in range(FT+1):
        for j in range(t):
            if not X>>j&1: s.add_clause([-lit(i,X),lit(i,X|1<<j)])
import os
if os.environ.get('LAB'):                       # restrict the labels: odd = majorities of odd sets with unit weights; dict = single terminals
    top=nvr; fam=[J for J in range(1,FT+1) if bin(J).count('1')%2 and (os.environ['LAB']=='odd' or bin(J).count('1')==1)]
    for i in range(n):
        sel=[]
        for J in fam:
            nvr+=1; sel.append(nvr)
            for X in range(H): maj=2*bin(X&J).count('1')>bin(J).count('1'); s.add_clause([-nvr,lit(i,X) if maj else -lit(i,X)])
        s.add_clause(sel)
def Z(X,p):
    global nvr
    if (X,p) not in z:
        nvr+=1; z[X,p]=nvr; top=lit(n-1,X)
        for i in range(n-1):
            l=lit(i,X); b=p>>i&1; s.add_clause([-nvr,top,l if b else -l]); s.add_clause([-nvr,-top,-l if b else l])
    return z[X,p]
t0=time.time(); it=nf=mx=0; seen=set(); out=open(f'work/comb_{sh}_{t}.txt','w'); szs=[]
while time.time()-t0<secs:
    if not s.solve(): print(f'RESULT UNSAT shape {sh} t={t} hubs {hubs}: no labelling left; {it} combinations, largest denominator {mx}, infeasible labellings {nf}, {time.time()-t0:.0f}s',flush=True); break
    m=s.get_model(); tr=lambda l:(m[abs(l)-1]>0)==(l>0); pats=sorted({sum(tr(lit(i,X))<<i for i in range(n)) for X in range(FT+1)}); it+=1
    srv.stdin.write(f'{ext} {len(pats)} '+' '.join(map(str,pats))+'\n'); srv.stdin.flush(); a=srv.stdout.readline().split()
    if not a: print('SERVER ENDED'); break
    if a[0]!='OK':
        nf+=1; lab=[]
        for i in range(n):
            T={X for X in range(FT+1) if tr(lit(i,X))}; mn=[X for X in T if not any(X>>j&1 and X^(1<<j) in T for j in range(t))]; lab.append(('u%d'%i if i<nu else 'v%d'%(i-nu))+':'+'|'.join(''.join(str(j) for j in range(t) if X>>j&1) for X in sorted(mn)))
        print(a[0],'after',it,f'{time.time()-t0:.0f}s:',' '.join(lab),flush=True)
        if nf>=stop: break
        s.add_clause([-lit(i,X) if tr(lit(i,X)) else lit(i,X) for i in range(n) for X in range(H)]); continue
    out.write(' '.join(a)+'\n'); out.flush(); mx=max(mx,int(a[1])); k=int(a[2]); bad=list(map(int,a[4+2*k:])); szs.append(len(bad)//2)
    for q in perm:
        S=frozenset(q[y] if not q[y]>>(n-1)&1 else q[y]^(Q-1) for y in bad)
        if S not in seen: seen.add(S); s.add_clause([Z(X,p) for X in range(1,H) for p in sorted(S)])
    if it%100==0: print(it,'bad sizes',szs[-6:],'den',mx,f'{time.time()-t0:.0f}s',flush=True)
else: print(f'TIME LIMIT shape {sh} t={t} after {it}, infeasible {nf}',flush=True)
srv.stdin.close()
