"""Referee checks of the proof itself (three-cube). Own code. 1: the repair algorithm on random dual solutions with atoms and
random choices, every claimed inequality asserted. 2: see-saw LP search for (c,w) and a dual ray violating the final inequality;
control = same search with (3) strengthened to c(dH_i)-1.05 g~, which must be violated. 3: positive separated regions in (14) and
the explicit Ju-Czech facets."""
import numpy as np, itertools, random, sys, time, re
from scipy.optimize import linprog
Q=list(itertools.product((0,1),repeat=3)); A=(1,1,1); B=(0,0,0); inn=[q for q in Q if q not in(A,B)]
E=[(x,tuple(1 if j==i else x[j] for j in range(3)),i) for x in Q for i in range(3) if x[i]==0]
subs=[frozenset(s) for r in range(7) for s in itertools.combinations(inn,r)]; Us=[s|{A} for s in subs]; Vs=subs[1:]
l1=[x for x in inn if sum(x)==1]; l2=[x for x in inn if sum(x)==2]; up={x:[y for y in l2 if all(a<=b for a,b in zip(x,y))] for x in l1}; dn={y:[x for x in l1 if y in up[x]] for y in l2}
def repair(rng):
    M=4                                                      # atoms per unit, so halves are exact (units doubled for r=D/2)
    Y=[rng.choice(Us) for _ in range(rng.randint(0,6))]; Y0=[rng.choice(Vs) for _ in range(rng.choice([0,0,1,2,3]))]
    if rng.random()<.5: Y=[u for u in Y if rng.random()<.5 or all(sum(x)>1 or x not in u or all(y in u for y in up[x]) for x in l1)]
    z=[max(sum((a in s)!=(b in s) for s in Y+Y0) for a,b,j in E if j==i)+rng.choice([0,0,0,1]) for i in range(3)]
    D=sum(z)-len(Y); assert D>=0
    Om=[(u,k) for k,u in enumerate(Y) for _ in range(2*M)]+[(frozenset([A]),'a')]*(D*M)+[(frozenset(Q)-{B},'b')]*(D*M); N=2*M
    assert len(Om)==sum(z)*N; ids=range(len(Om)); P={x:{o for o in ids if x in Om[o][0]} for x in Q}; zz={x:N*sum(a*b for a,b in zip(z,x)) for x in Q}
    n={x:N*sum(x in v for v in Y0) for x in inn}; r={x:D*M-n[x] for x in inn}; d={x:len(P[x])-zz[x] for x in inn}
    assert all(abs(d[x])<=r[x] for x in inn)                 # (a)
    Ps={x:set(P[x]) for x in Q}; tot=0
    for x in l1:
        for y in up[x]:
            nn=sorted(P[x]-P[y]); assert 2*len(nn)<=d[x]-d[y]-abs(n[x]-n[y]); tot+=len(nn)     # (b)
            rng.shuffle(nn); assert len(nn)%2==0; h=len(nn)//2; Ps[x]-=set(nn[:h]); Ps[y]|=set(nn[h:])
    for x in l1: assert 2*(len(P[x])-len(Ps[x]))<=d[x]+r[x]
    for y in l2: assert 2*(len(Ps[y])-len(P[y]))<=r[y]-d[y]
    nest=lambda: all(Ps[x]<=Ps[y] for x in l1 for y in up[x])
    assert nest(); pick=lambda s,k:set(rng.sample(sorted(s),k)); st=[0,0,0]
    for x in l1:
        if len(Ps[x])>zz[x]: Ps[x]-=pick(Ps[x],len(Ps[x])-zz[x]); st[0]+=1
    for y in l2:
        if len(Ps[y])<zz[y]: Ps[y]|=pick(set(ids)-Ps[y],zz[y]-len(Ps[y])); st[0]+=1
    assert nest()
    for y in l2:
        if len(Ps[y])>zz[y]: Ps[y]-=pick(Ps[y]-Ps[dn[y][0]]-Ps[dn[y][1]],len(Ps[y])-zz[y]); st[1]+=1
    assert nest()
    for x in l1:
        if len(Ps[x])<zz[x]: Ps[x]|=pick((Ps[up[x][0]]&Ps[up[x][1]])-Ps[x],zz[x]-len(Ps[x])); st[2]+=1
    assert nest() and all(len(Ps[x])==zz[x] for x in Q) and all(len(Ps[a]^Ps[b])==N*z[i] for a,b,i in E)
    assert all(len(Ps[x]^P[x])<=r[x] for x in inn)
    return tot>0,st
inc=lambda s:np.array([(a in s)!=(b in s) for a,b,i in E],float); wv=lambda s:np.array([x in s for x in inn],float)
IU=np.array([inc(u) for u in Us]); IV=np.array([inc(v) for v in Vs]); WU=np.array([wv(u) for u in Us]); WV=np.array([wv(v) for v in Vs]); Dir=np.array([[i==j for a,b,i in E] for j in range(3)],float)
Sy=np.abs(WU[:,None]-WU[None]); iA=Us.index(frozenset([A])); iB=Us.index(frozenset(Q)-{B})
def seesaw(rng,k3):                                          # maximise F(ray;c,w) alternately, |z|=1, |c|+|w|=1
    c=rng.random(12)*(rng.random(12)<rng.uniform(.3,1)); w=rng.random(6)*(rng.random(6)<rng.uniform(.3,1))*rng.uniform(.1,2)+1e-9
    if rng.random()<.5: c=np.ceil(3*c); w=np.ceil(2*w)
    best=-9
    for _ in range(12):
        f=(IU@c+Sy@w).min(1) if False else np.array([(IU@c+Sy[i]@w).min() for i in range(64)]); g=(f[iA]+f[iB]-w.sum())/2
        r=linprog(-np.r_[f-g,WV@w,g*k3-Dir@c],A_ub=np.hstack([IU.T,IV.T,-Dir.T]),b_ub=np.zeros(12),A_eq=[np.r_[np.zeros(64+63),1,1,1]],b_eq=[1],method='highs'); y,y0,z=r.x[:64],r.x[64:127],r.x[127:]
        sup=sorted(set(np.flatnonzero(y>1e-12))|{iA,iB}); m=len(sup); D=k3*1-y.sum(); assert D>-1e-9
        obj=np.r_[-Dir.T@z, y0@WV-max(D,0)/2, [y[i]+(max(D,0)/2 if i in(iA,iB) else 0) for i in sup]]
        Aub=np.vstack([np.hstack([-IU,-Sy[i],np.eye(m)[[j]*64]]) for j,i in enumerate(sup)])
        q=linprog(-obj,A_ub=Aub,b_ub=np.zeros(len(Aub)),A_eq=[np.r_[np.ones(18),np.zeros(m)]],b_eq=[1],bounds=[(0,None)]*18+[(None,None)]*m,method='highs'); v=-q.fun; c,w=q.x[:12],q.x[12:18]
        if v<=best+1e-10: break
        best=v; w=w+1e-3*rng.random(6)*(rng.random()<.3); c=c+1e-3*rng.random(12)*(rng.random()<.3)
    return best
if __name__=='__main__':
    lim=float(sys.argv[1]); print('START',time.ctime()); rng=random.Random(5); t0=time.time(); k=nz=0; st=np.zeros(3,int)
    while time.time()-t0<lim/3: a,s=repair(rng); k+=1; nz+=a; st+=s
    print('repair: random dual solutions',k,'all asserts hold; with something to halve:',nz,'; uses of steps 1,2,3:',st.tolist(),flush=True)
    for k3,name in ((1.0,'theorem'),(1.05,'CONTROL 1.05 g')):
        r=np.random.default_rng(7); t0=time.time(); b=[]
        while time.time()-t0<lim/3: b.append(seesaw(r,k3))
        print('see-saw',name,': runs',len(b),'max F =',float(max(b)),'runs with F>1e-7:',sum(x>1e-7 for x in b),flush=True)
    tex=open(sys.argv[2]).read(); eq=re.findall(r'\\label\{(app:hec7-facet-\w+)\}',tex); blocks=re.findall(r'\\HECfacetbox\{%(.*?)\\label\{(app:hec7-facet-\w+)\}',tex,re.S)
    blocks.append((r'5S_{ACDE}+4S_{BCDF}+4S_{BCEG}+5S_{ACFG}\geq 4S_{B}+2S_{ADE}+3S_{ACEF}+2S_{BCDEF}+S_{ACDG}+2S_{AFG}+2S_{BCEFG}','inequality (14)'))
    for tx,lb in blocks:
        l,r=tx.split(r'\geq'); par=lambda s,sg:[(sg*int(c or 1),R) for c,R in re.findall(r'(\d*)S_\{?([A-GO]+)\}?',s)]; T=par(l,1)+par(r,-1); o=[]
        for p,q in itertools.combinations('ABCDEFGO',2):
            v=sum(c for c,R in T if (p in R)!=(q in R))
            if v: o.append((p+q,v,len({frozenset(R) if p in R else frozenset('ABCDEFGO')-set(R) for c,R in T if c>0 and (p in R)!=(q in R)})))
        print(lb,len(T),'terms; (pair, value on Bell pair, distinct positive separating regions):',o)
    print('RESULT done')
