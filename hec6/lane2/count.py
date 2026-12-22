"""How many extreme valid inequalities e' (LHS in AX_1..4, AB; Bell value 1) are there for a label class? Sample with generic random graphs."""
import collections; from homo import *; from classes import *
def gen(rng,real):
    u=rng.random(); c=rng.random(M)*(rng.random(M)<rng.choice([.3,.5,.8,1]))
    if u<.5: c[DIR==4]*=rng.choice([.2,1,4]); ins=np.array([e[0]>=16 for e in E]); c[ins]*=rng.choice([.3,1,3])
    return c/c.sum()+1e-5*rng.random(M)
if __name__=='__main__':
    real=eval(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); sec=float(sys.argv[3]); s=Stage(real); seen=collections.Counter(); t0=time.time(); n=0; g4=0
    while time.time()-t0<sec:
        h,z,b=s.extract(gen(rng,real),0); n+=1; k=tuple(np.round(np.concatenate([z,b]),4)); seen[k]+=1
        if n in (50,100,200,400,800,1600,3200): print(n,'distinct',len(seen),'singletons',sum(v==1 for v in seen.values()),f'{time.time()-t0:.0f}s',flush=True)
    print('RESULT',real,n,'distinct',len(seen),'singletons',sum(v==1 for v in seen.values()),'all four z>0',sum(all(q>0 for q in k[:4]) for k in seen),'z',collections.Counter(k[:5] for k in seen).most_common(4))
