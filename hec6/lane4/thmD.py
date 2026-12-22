"""end-to-end test of Theorem D: certificate graphs and perturbed ones on the 4-cube with 8 pendant terminals; LP for new weights c' inside K only, lower bounds for a
random family of Z covered by two chains.  Control: the certificate's own antichain of four must be infeasible."""
import json,sys,time; from g3 import *; from verify4 import maxflow
def lp(m,Ed,lab,w,H,src,low):   # max slack s: c'(dH_i)<=H_i, flow_k >= low_k + s
    n=1<<m; nE=len(Ed); t=len(lab); K=len(src); ne=nE+t; nv=nE+K*ne+1; f=lambda k,e:nE+k*ne+e; inf=np.inf; h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
    lo=np.full(nv,-inf); lo[:nE]=0; up=np.full(nv,inf)
    for k in range(K): lo[[f(k,nE+j) for j in range(t)]]=[-a for a in w]; up[[f(k,nE+j) for j in range(t)]]=w
    h.addVars(nv,lo,up); h.changeColCost(nv-1,-1.)
    for i in range(m): ix=[e for e,(x,y,a) in enumerate(Ed) if a==i]; h.addRow(-inf,float(H[i]),len(ix),np.array(ix,np.int32),np.ones(len(ix)))
    inc=[[] for _ in range(n)]
    for e,(x,y,i) in enumerate(Ed): inc[x].append((e,-1));inc[y].append((e,1))
    for j,l in enumerate(lab): inc[l].append((nE+j,1))
    for k in range(K):
        for e in range(nE):
            for s in (1,-1): h.addRow(-inf,0.,2,np.array([f(k,e),e],np.int32),np.array([s,-1.]))
        for v in range(1,n-1): h.addRow(0.,0.,len(inc[v]),np.array([f(k,e) for e,_ in inc[v]],np.int32),np.array([float(s) for _,s in inc[v]]))
        ix=[f(k,e) for e,s in inc[n-1]]+[f(k,nE+j) for j in range(t) if j in src[k]]+[nv-1]; co=[-float(s) for e,s in inc[n-1]]+[1.]*len(src[k])+[-1.]; h.addRow(float(low[k]),inf,len(ix),np.array(ix,np.int32),np.array(co))
    h.run(); return -h.getInfo().objective_function_value
if __name__=='__main__':
    cpu=float(sys.argv[1]); rng=np.random.default_rng(0); t0=time.process_time(); st=dict(two=[0,0],ctrl=[0,0],rnd=[0,0]); rej=0
    certs=[json.load(open(f'cert_4_333_{i}.json')) for i in range(8)]
    while time.process_time()-t0<cpu:
        d=certs[rng.integers(8)]; m=4;n=16; Ed=[(x,x|1<<i,i) for x in range(n) for i in range(m) if not x>>i&1]; lab=d['labels']; c={(x,y):v for x,y,v in d['edges']}; w=list(d['w']); rnd=rng.random()<.5
        if rnd:
            for e in list(c): c[e]=max(0,c[e]+int(rng.integers(-1,2)))
        t=len(lab); G=[(x,y,v) for (x,y),v in c.items() if v]+[(lab[j],('T',j),w[j]) for j in range(t)]+[(15,0,0)]; Te=[('T',j) for j in range(t)]
        S=lambda Z:maxflow(G,[15]+[Te[j] for j in Z],[0]+[Te[j] for j in range(t) if j not in Z]); sab=maxflow(G,[15,0],Te); g=(S([])+S(range(t))-sab)/2
        X=[[j for j in range(t) if lab[j]>>i&1] for i in range(m)]; H=[sum(c.get((x,y),0) for x,y,a in Ed if a==i) for i in range(m)]
        if g<=0 or any(S(X[i])!=H[i] for i in range(m)) or sab!=sum(w): rej+=1; continue      # normal form: H_i are min cuts, K is a min cut of AB
        test=lambda fam: lp(m,Ed,lab,w,[h-g for h in H],[frozenset(z) for z in fam]+[frozenset(),frozenset(range(t))],[S(z)-g for z in fam]+[S([])-g,S(range(t))-g])>=-1e-7
        def chain():
            o=[int(v) for v in rng.permutation(t)]; return [tuple(o[:k]) for k in sorted(rng.choice(np.arange(1,t),int(rng.integers(1,5)),replace=False))]
        key='rnd' if rnd else 'two'; ok=test(chain()+chain()); st[key][0]+=1; st[key][1]+=ok
        if not rnd and st['ctrl'][0]<16: st['ctrl'][0]+=1; st['ctrl'][1]+=test([[j for j in range(t) if d['sigma'][j][k]] for k in range(4)])
    print('RESULT thmD [tests, repairable]: two chains on certificate graphs',st['two'],'| on perturbed graphs',st['rnd'],'| control, own antichain of 4 (must be 0 repairable)',st['ctrl'],'rejected',rej,round(time.process_time()-t0,1))
