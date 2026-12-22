"""List extreme e' (Bell value 1) for a class, scaled to integers; check each with worst(); names: terminals by label."""
import collections,pickle; from count import *; from fractions import Fraction; from math import lcm
def integ(k):
    f=[Fraction(float(x)).limit_denominator(60) for x in k]; L=1
    for x in f: L=lcm(L,x.denominator)
    return tuple(int(x*L) for x in f)
if __name__=='__main__':
    real=eval(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); sec=float(sys.argv[3]); s=Stage(real); seen=collections.Counter(); first={}; t0=time.time(); n=0
    while time.time()-t0<sec:
        h,z,b=s.extract(gen(rng,real),0); n+=1; k=integ(np.concatenate([z,b])); seen[k]+=1; first.setdefault(k,(z,b))
    low=0; bad=0
    for k,(z,b) in first.items():
        if time.time()-t0>sec*1.6: break
        c=s.worst(z,b,0); h=s.h01(c,z,b)[0]; low=min(low,h); bad+=h<-TOL
    print('RESULT',real,'samples',n,'distinct',len(seen),'singletons',sum(v==1 for v in seen.values()),'checked by worst: lowest h',round(low,6),'failures',bad)
    pickle.dump((real,seen),open('verts_'+'_'.join(map(str,real))+'.pkl','wb')); nm=['A','B']+[format(l,'04b') for l in real[:-1]]; tot=len(real)
    sizes=collections.Counter((sum(1 for q in k[:4] if q),k[4]>0,sum(k[:4])) for k in seen); print('(regions used, AB used, sum z):',sorted(sizes.items())); used=set()
    for k in seen: used|={r for r,x in zip(s.r,k[5:]) if x}
    print('regions ever used on the right',len(used),'of',s.nr)
    def nice(r): 
        S_=[i for i in range(len(nm)) if r>>i&1]; T_=[x for i,x in enumerate(nm) if i in S_]
        if 'A' in T_ and 'B' in T_ or ('B' in T_ and 'A' not in T_): T_=[x for x in nm+[format(real[-1],'04b')] if x not in T_]
        return '.'.join(T_)
    for k,v in sorted(seen.items(),key=lambda q:-q[1]):
        if all(k[:4]): print(v,'z',k[:5],' > ',' + '.join((str(x) if x>1 else '')+'['+nice(r)+']' for r,x in zip(s.r,k[5:]) if x)[:230])
