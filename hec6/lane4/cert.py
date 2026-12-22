"""turn a full-cube violation into an integer certificate: contraction data p (integers), integer graph (c,w), t terminals. usage cert.py pkl out.json [k]"""
import sys,pickle,json,time; from fractions import Fraction as F; from math import lcm; from g3 import *; import itertools
def rat(v,D=400): f=F(float(v)).limit_denominator(D); assert abs(float(f)-v)<1e-6,v; return f
def graphlp(m,N,z,p,b,lab,sig):
    n=1<<m; E=[(x,x|1<<i,i) for x in range(n) for i in range(m) if not x>>i&1]; nE=len(E); t=len(lab); nc=N+2; beta=sum(z)-sum(b)
    src=[[s[k] for s in sig]+[1,0] for k in range(N)]+[[0]*t+[1,0],[1]*t+[1,0]]  # last: S(B)=cut{A,T | B}
    ne=nE+t; nv=ne+nc*ne+nc; fv=lambda j,e:ne+j*ne+e; val=lambda j:ne+nc*ne+j; inf=np.inf; h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
    h.addVars(nv,np.r_[np.zeros(ne),np.full(nc*ne,-inf),np.zeros(nc)],np.full(nv,inf))
    inc=[[] for _ in range(n)]
    for e,(x,y,i) in enumerate(E): inc[x].append((e,-1)); inc[y].append((e,1))     # flow x->y
    for j,l in enumerate(lab): inc[l].append((nE+j,1))                             # flow terminal -> label
    for j in range(nc):
        for e in range(ne):
            for s in (1,-1): h.addRow(-inf,0.,2,np.array([fv(j,e),e],np.int32),np.array([s,-1.]))
        for v in range(1,n-1): h.addRow(0.,0.,len(inc[v]),np.array([fv(j,e) for e,_ in inc[v]],np.int32),np.array([float(s) for _,s in inc[v]]))
        # value = net flow out of sources: A (vertex n-1) and source terminals
        idx=[];co=[]
        for e,s in inc[n-1]: idx.append(fv(j,e));co.append(-float(s))
        for q in range(t):
            if src[j][q]: idx.append(fv(j,nE+q));co.append(1.)
        idx.append(val(j));co.append(-1.); h.addRow(0.,0.,len(idx),np.array(idx,np.int32),np.array(co))
    # labels may sit at A or B? not used
    h.addRow(0.,1.,t,np.arange(nE,ne,dtype=np.int32),np.ones(t))
    de=[sum(abs(p[k][l]-s[k]*b[k]) for k in range(N)) for l,s in zip(lab,sig)]
    g=np.zeros(nv)
    for e,(x,y,i) in enumerate(E): g[e]=-z[i]
    for j in range(t): g[nE+j]=-float(de[j])-beta/2
    for k in range(N): g[val(k)]=b[k]
    g[val(N)]=g[val(N+1)]=beta/2
    h.changeColsCost(nv,np.arange(nv,dtype=np.int32),-g); h.run(); x=np.array(h.getSolution().col_value); return g@x,E,x[:nE],x[nE:ne]
def make(rec,name):
    m0,w0,sh,side,E,c,T,q,lab=rec; N=max(c)+1; N=(len(q)-m0)//((1<<m0)+0) if False else N
    n0=1<<m0; NN=(len(q)-m0)//n0; p=q[:NN*n0].reshape(NN,n0); z=q[NN*n0:]; keep=[i for i in range(m0) if z[i]>1e-9]; m=len(keep); n=1<<m
    up=lambda x:sum(1<<keep[j] for j in range(m) if x>>j&1); p=np.array([[p[k][up(x)] for x in range(n)] for k in range(NN)]); p[:,n-1]=[q[k*n0+n0-1] for k in range(NN)]; z=z[keep]; down=lambda l:sum(1<<j for j in range(m) if l>>keep[j]&1)
    zf=[rat(v) for v in z]; pf=[[rat(v) for v in r] for r in p]; D=lcm(*[f.denominator for f in zf],*[f.denominator for r in pf for f in r]); zi=[int(f*D) for f in zf]; pi=[[int(f*D) for f in r] for r in pf]; b=[r[n-1] for r in pi]
    lab=[down(l) for l in lab]; sig=[]
    for v,s in enumerate(side):
        cs={k for e,k in zip(E,c) if v in e}; sig.append([int((k in cs)==(s==0)) for k in range(NN)])
    val,Ed,cc,ww=graphlp(m,NN,[float(a) for a in zi],pi,b,lab,sig)
    if val<1e-7: return None
    cf=[rat(v,2000) for v in cc]; wf=[rat(v,2000) for v in ww]; D2=lcm(*[f.denominator for f in cf+wf]); d=dict(m=m,N=NN,z=zi,b=b,p=pi,labels=lab,sigma=sig,edges=[[x,y,int(f*D2)] for (x,y,i),f in zip(Ed,cf) if f>0],w=[int(f*D2) for f in wf],shape=sh)
    json.dump(d,open(name,'w')); return m,NN,'t',len([w for w in d['w'] if w]),'z',zi,'b',b,'edges',len(d['edges']),'maxw',max([e[2] for e in d['edges']]+d['w']),'viol',round(val*D2,3)
if __name__=='__main__':
    R=pickle.load(open(sys.argv[1],'rb')); R.sort(key=lambda r:(r[0],-r[1])); done=0
    for i,r in enumerate(R[:8]):
        try: o=make(r,sys.argv[2].replace('.json',f'_{i}.json'))
        except AssertionError as e: o=('rational',str(e))
        print('RESULT cert',sys.argv[2],i,r[2],o,flush=True)
