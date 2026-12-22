"""minimal infeasible sets of regions for a labelling (matching pool). usage: core.py shape nu nv t hubs labels"""
import sys,subprocess,random
sh,nu,nv,t,hubs=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]; n=nu+nv; Q=1<<n; FT=(1<<t)-1
srv=subprocess.Popen(['./lpsrv',str(nu),str(nv),open(f'shape{sh}.txt').read().strip(),hubs,'1'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); srv.stdout.readline()
def feas(ps):
    ps=sorted(ps); srv.stdin.write(f'0 {len(ps)} '+' '.join(map(str,ps))+'\n'); srv.stdin.flush(); a=srv.stdout.readline().split(); return a[0]!='INF',a
L=[]
for w in sys.argv[6].split():
    mn=[sum(1<<int(c) for c in q) for q in w.split(':')[1].split('|')]; L.append([int(any(m&~X==0 for m in mn)) for X in range(FT+1)])
pat=lambda X: sum(L[i][X]<<i for i in range(n)); name=lambda X:''.join(str(j) for j in range(t) if X>>j&1)
def show(o): return 'u-off:'+''.join(str(u) for u in range(nu) if not o>>u&1)+' v-on:'+''.join(str(v) for v in range(nv) if o>>(nu+v)&1)
found=set()
for seed in range(30):
    R=[X for X in range(1,FT)]; random.Random(seed).shuffle(R); K=list(R)
    for X in R:
        K2=[Y for Y in K if Y!=X]
        if not feas({pat(Y) for Y in K2})[0]: K=K2
    found.add(tuple(sorted(K)))
found=sorted(found,key=len); print(len(found),'cores, sizes',[len(c) for c in found])
for K in found[:2]:
    ok,a=feas({pat(Y) for Y in K}); ps=sorted({pat(Y) for Y in K}); w=dict(zip(ps,map(float,a[1:])))
    for Y in K: print('  X=%-5s'%name(Y),show(pat(Y)),' weight',w[pat(Y)])
    print()
