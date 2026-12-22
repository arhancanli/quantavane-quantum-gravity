"""Among sampled five-label extreme inequalities with all four regions: which are covered by Theorem L (separated negatives a chain) or Theorem C?"""
import collections; from sclass import C,st,near,gen,nm,np,TOL
import sys,time; rng=np.random.default_rng(9); t0=time.time(); cnt=collections.Counter(); ex=None; seen=set(); n=0
while time.time()-t0<100:
    for i,s in enumerate(st):
        if i==0: continue
        h,z,b=s.extract(near(rng) if rng.random()<.6 else gen(rng,None),0); n+=1; k=(i,)+tuple(np.round(np.concatenate([z,b]),4))
        if k in seen: continue
        seen.add(k)
        if min(z[:4])<1e-7: cnt['three regions or fewer: Theorem A']+=1; continue
        N=[int(r)>>2 if r&1 else ((1<<s.k-2)-1)^(int(r)>>2) for r in s.r[(b>1e-7)&(s.sep>0)]]; ns=int(((b>1e-7)&(s.sep==0)).sum())
        chain=all(x&y in(x,y) for x in N for y in N)
        q='Theorem L' if chain else 'Theorem C' if len(N)==2 and ns==0 else 'NOT covered'; cnt[q]+=1
        if q=='NOT covered' and ex is None: ex=(nm(C[i]),len(N),ns,np.round(z,3).tolist())
print('RESULT samples',n,'distinct',len(seen),dict(cnt),'first not covered: class, separated neg, other neg, z',ex)
