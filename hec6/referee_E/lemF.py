# Lemma F on the two printed graphs (x = 0 is the largest there): are the printed p, z a certificate of the claimed shape? exact integers
import sys; sys.argv=['x','0']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from ctl import data,flow
for fn in ('cert_4_333_0.json','cert_3_355_0.json'):
    m,z,b,p,tl,E=data(fn); N=len(b); top=(1<<m)-1; n=(1<<m)+len(tl)
    d=lambda x,y:sum(z[i] for i in range(m) if (x^y)>>i&1)
    eq=sum(sum(abs(p[k][x]-p[k][y]) for k in range(N))==d(x,y) for x,y,_ in E)
    G=[tuple(e) for e in E]+[((1<<m)+j,x,1) for j,(x,s) in enumerate(tl)]; ter=[(1<<m)+j for j in range(len(tl))]
    bad=lev=0
    for k in range(N):
        Zk=[ter[j] for j in range(len(tl)) if tl[j][1][k]]; S=flow(n,G,[top]+Zk,[0]+[v for v in ter if v not in Zk])
        for s in range(b[k]):
            c=sum(w for x,y,w in E if (p[k][x]>s)!=(p[k][y]>s))+sum((p[k][x]>s)!=bool(sg[k]) for x,sg in tl); lev+=1; bad+=c!=S
    print(fn,'edges of positive weight with equality',eq,'of',len(E),'; level cuts of p_k that are not min cuts of AZ_k:',bad,'of',lev)
