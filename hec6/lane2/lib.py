"""Library of failing LOCAL patterns (every boundary vertex = terminal), drawn blind: random W, random small integer weights per edge."""
import pickle; from homo import *
def draw(rng):
    if rng.random()<.6: return local(rng)
    u=rng.random(); pool=L2+L3 if u<.35 else L1+L2 if u<.7 else L1+L2+L3; W=[x for x in pool if rng.random()<rng.choice([.7,.9])]; c=np.zeros(M)
    if len(W)>10: W=[int(x) for x in rng.permutation(W)[:10]]
    if len(W)<6: return None,W
    def path(a,b,w):
        z=a
        for i in rng.permutation([i for i in range(4) if (a^b)>>i&1]): y=z^(1<<int(i)); c[IX[(16|min(y,z),16|max(y,z))]]+=w; z=y
    cov=[(x,y) for x in W for y in W if x!=y and x&y==x and not any(x!=q!=y and x&q==x and q&y==q for q in W)]; pd=rng.choice([.7,.9,1])
    for x,y in cov: 
        if rng.random()<pd: path(y,x,float(rng.integers(1,3) if rng.random()<.2 else 1))
    for x in W:
        up=rng.integers(0,4); dn=rng.integers(0,4); path(15,x,float(up)); path(x,0,float(dn)); c[IX[(x,16|x)]]+=rng.integers(1,3)
    return c/c.sum(),W
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); out=[]; n=0; gen=[0,0]
    while time.time()-t0<float(sys.argv[2]):
        c,W=draw(rng); n+=1
        if c is None: continue
        s=Stage(W); h,z,b=s.extract(c,0)
        if h<-1e-4: out.append((c,W,h))
    k={}
    for c,W,h in out: k[len(W)]=k.get(len(W),0)+1
    print('RESULT draws',n,'failing local patterns',len(out),'by |W|',k,'distinct W',len({tuple(sorted(W)) for _,W,_ in out})); pickle.dump(out,open(f'lib_{sys.argv[1]}.pkl','wb'))
