"""Walk on failing (terminal set, graph) pairs. FACT used: if T fails then T+{v} fails (same graph), so the failing label sets are an up-set.
Start: failing local pattern (all of W terminals). Shrink: try to remove terminals in random order. Then: add a random label, try to remove others.
Counts attempts and successes of removals by size, and the label classes reached at each size. Goal: size 5."""
import pickle,glob,json,collections; from homo import *; from classes import canon,antichain; from sweep import sym,perm
nm=lambda L:' '.join(format(x,'04b') for x in L)
def main(seed,tot):
    rng=np.random.default_rng(seed); LIB=[x for f in sorted(glob.glob('lib_*.pkl')) for x in pickle.load(open(f,'rb'))]; att=collections.Counter(); suc=collections.Counter(); cl=collections.defaultdict(collections.Counter); t0=time.time(); chains=0; best=[]; th5=collections.Counter(); lastp=0
    def dump(fin=False):
        json.dump(dict(att=att,suc=suc,cl={str(k):dict(v) for k,v in cl.items()},th=dict((str(k),v) for k,v in th5.items())),open(f'chain_{seed}.json','w'))
        print('RESULT' if fin else 'state',f'{time.time()-t0:.0f}s chains',chains,'removal success/attempts by size before removal',{k:f'{suc[k]}/{att[k]}' for k in sorted(att)},'classes reached',{k:len(v) for k,v in sorted(cl.items())},flush=True)
    while time.time()-t0<tot:
        c,W,_=LIB[rng.integers(len(LIB))]; c,W=sym(c,W,perm[rng.integers(24)],15*int(rng.integers(2))); c=c*(1+rng.choice([0,.02,.1])*rng.random(M)); c/=c.sum(); T=[int(x) for x in W]
        if Stage(T).extract(c,0)[0]>-TOL: continue
        chains+=1; fails=0; steps=0; reached=False
        while time.time()-t0<tot and steps<60:
            # choose removable terminal
            order=[int(x) for x in rng.permutation(T)]; done=False
            for v in order:
                keep=[x for x in T if x!=v]; steps+=1; att[len(T)]+=1; c2,th=remove(keep,v,c,rng,rounds=18 if len(T)>6 else 30,kicks=1 if len(T)>6 else 3)
                if len(T)==6: th5[round(max(float(th),0),2)]+=1
                if c2 is not None:
                    suc[len(T)]+=1; T=keep; c=c2; done=True; fails=0; cl[len(T)][nm(canon(T))]+=1
                    if len(T)<=5: best.append((T,c)); pickle.dump(best,open(f'five_{seed}.pkl','wb')); print('FIVE',nm(T),th,flush=True)
                    if len(T)==6: pickle.dump((T,c),open(f'six_{seed}_{chains}_{steps}.pkl','wb')) if cl[6][nm(canon(T))]==1 else None
                    break
                fails+=1
                if time.time()-t0>tot or (fails>=5 and len(T)>=7): break
            reached|=len(T)<=6
            if len(T)<5 or (fails>=5 and not reached) or fails>=30: break
            if len(T)>8 and reached: break
            if len(T)<=6 or (reached and not done):
                add=[x for x in range(16) if x not in T]; T=T+[int(rng.choice(add))]
                if len(T)>9: break
            if time.time()-t0-lastp>120: lastp=time.time()-t0; dump()
    dump(True); print({k:v.most_common(8) for k,v in cl.items() if k<=6})
if __name__=='__main__': main(int(sys.argv[1]),float(sys.argv[2]))
