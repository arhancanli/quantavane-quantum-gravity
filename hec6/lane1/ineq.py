"""Given a valid inequality e (dict region string->coef, LHS>=RHS written as positive/negative), test whether
e' = e - (e(b_AB)/2) I(A:B) is valid, by one LP over all graphs on the label types of LHS(e') = LHS(e)+AB.
value>0 with a graph = e' is violated by a realisable vector = counterexample to CLAIM(t)."""
import sys; sys.path.insert(0,'.')
from cegar import *
import re
def parse(s,names):   # names: string of terminal letters in order; A first, B second. returns {mask:coef}
    L,Rr=s.replace(' ','').split('>='); e={}
    for part,sg in ((L,1),(Rr,-1)):
        for tok in re.findall(r'(\d*)S([A-Z]+)',part):
            m=sum(1<<names.index(ch) for ch in tok[1]); e[m]=e.get(m,0)+sg*(int(tok[0]) if tok[0] else 1)
    return e
def norm(e,t):
    full=(1<<(t+2))-1; o={}
    for m,c in e.items():
        if m>>1&1: m=full^m
        if m and c: o[m]=o.get(m,0)+c
    return {m:c for m,c in o.items() if abs(c)>1e-12}
def restrict(e,maps,t2):   # maps: old bit-> new bit or None (terminal emptied)
    o={}
    for m,c in e.items():
        q=0
        for b,nb in enumerate(maps):
            if m>>b&1 and nb is not None: q|=1<<nb
        o[q]=o.get(q,0)+c
    return norm(o,t2)
def check(e,t,maxit=150,tol=1e-7,bell=True,limit=900):
    full=(1<<(t+2))-1; e=norm(e,t); delta=sum(c for m,c in e.items() if m&1)
    f=dict(e); 
    if bell and abs(delta)>1e-9:
        for m,c in ((1,-delta/2),(full&~2,-delta/2),(full&~3,delta/2)): f[m]=f.get(m,0)+c
    f={m:c for m,c in f.items() if abs(c)>1e-9}; Ls=[m for m,c in f.items() if c>0]; Rs=[m for m,c in f.items() if c<0]
    ty=types(Ls,t,limit)
    if ty is None: return 'large',None,delta,None
    P=Stage.__new__(Stage); lab=np.array(ty,np.int8); idd={x:i for i,x in enumerate(ty)}; want=[tuple(int(r>>k&1) for r in Ls) for k in range(t+2)]
    if any(x not in idd for x in want): return 'bad',None,delta,None
    term=[idd[x] for x in want]
    if len(set(term))<t+2:   # merge equal terminals: cuts separating them are infinite -> inequality fails trivially or terms never appear
        for m in Rs:
            for i in range(t+2):
                for j in range(i):
                    if term[i]==term[j] and (m>>i&1)!=(m>>j&1): return 'BAD-boundary',None,delta,None
    n=len(ty); D=np.zeros((n,n),np.int16)
    for k in range(lab.shape[1]): D+= (lab[:,None,k]!=lab[None,:,k])
    E=[(i,j) for i in range(n) for j in range(i+1,n) if D[i,j]==1 or not ((D[i]+D[j]==D[i,j])&(D[i]>0)&(D[j]>0)).any()]; E=np.array(E); M=len(E)
    cost=sum(f[m]*(lab[E[:,0],k]!=lab[E[:,1],k]) for k,m in enumerate(Ls)).astype(float)
    h=highspy.Highs(); h.setOptionValue('output_flag',False); inf=highspy.kHighsInf
    for k in range(M): h.addVar(0,inf); h.changeColCost(k,float(cost[k]))
    for k,m in enumerate(Rs): h.addVar(0,1e3); h.changeColCost(M+k,float(f[m]))
    h.addRow(-inf,1.0,M,np.arange(M,dtype=np.int32),np.ones(M))
    ut=term
    for it in range(maxit):
        h.run(); x=np.array(h.getSolution().col_value); W=np.zeros((n,n)); W[E[:,0],E[:,1]]=np.maximum(x[:M],0); W=W+W.T; new=0
        # terminals sharing a node: use unique node ids
        nodes=sorted(set(term)); regs=[]
        for m in Rs: regs.append(sum(1<<nodes.index(term[i]) for i in range(t+2) if m>>i&1) if True else 0)
        regs=[sum({nodes.index(term[i]):1<<nodes.index(term[i]) for i in range(t+2) if m>>i&1}.values()) for m in Rs]
        v,sd=cuts(W,nodes,regs)
        for k in range(len(Rs)):
            if x[M+k]>v[k]+tol:
                idx=np.nonzero(sd[k][E[:,0]]!=sd[k][E[:,1]])[0].astype(np.int32); h.addRow(0,inf,len(idx)+1,np.append(idx,M+k).astype(np.int32),np.append(np.ones(len(idx)),-1.)); new+=1
        if not new: break
    val=-sum(f[m]*v[k] for k,m in enumerate(Rs))-float(cost@x[:M])
    return ('VIOLATED' if val>1e-6 else 'valid') if not new else 'maxit',val,delta,(W,term,ty,Ls)
if __name__=='__main__':
    N='ABCDEFGO'
    I={'14':'5SACDE+4SBCDF+4SBCEG+5SACFG>=4SB+2SADE+3SACEF+2SBCDEF+SACDG+2SAFG+2SBCEFG',
     'B1':'4SABCE+7SACEF+6SBDEF+6SBCEG+5SADEG>=SA+5SB+3SACE+SACDE+3SBCDE+2SBCDEF+SBCG+SDG+SADG+3SABCEG+SACFG+SBCFG+2SADFG+SBDFG',
     'B2':'8SABDE+12SACEF+10SBDEF+8SBCEG+10SADEG>=8SB+6SADE+2SBCDE+2SACF+2SAEF+2SBEF+4SABDEF+4SBCDEG+6SACFG+2SBCFG+2SBDFG+2SAEFG',
     'B3':'5SACDE+4SABDF+6SBCDF+4SBCEG+5SACFG>=4SB+SBCD+2SACE+SBCF+2SADF+4SABCDF+SADEF+2SBDEF+2SACG+SADFG+2SBDFG'}
    for nm,s in I.items():
        e=parse(s,N); t0=time.time(); r0=check(e,6,bell=False); r1=check(e,6); print(nm,'t=6: e itself',r0[0],r0[1],'| minus I:',r1[0],None if r1[1] is None else round(r1[1],6),'delta',r1[2],round(time.time()-t0,1),'s',flush=True)
        out=[]
        for k in range(2,8):
            maps=[None if b==k else (b if b<k else b-1) for b in range(8)]; r=check(restrict(norm(e,6),maps,5),5); out.append(('drop '+N[k],r[0],None if r[1] is None else round(r[1],7),r[2]))
        for j in range(2,8):
            for k in range(j+1,8):
                maps=[(b if b<k else b-1) if b!=k else j for b in range(8)]; r=check(restrict(norm(e,6),maps,5),5); out.append((N[j]+'='+N[k],r[0],None if r[1] is None else round(r[1],7),r[2]))
        from collections import Counter
        print('   t=5 restrictions:',Counter(o[1] for o in out),'nonvalid:',[o for o in out if o[1]!='valid'],'deltas',sorted({o[3] for o in out}),round(time.time()-t0,1),'s',flush=True)
