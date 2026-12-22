import sys; sys.argv=['x','3','0','3','hec5']
exec(open('split5.py').read().split('best=0;starts=0')[0])
# distribution of g, lam for structured random graphs (T independent, g>0): sample F, w
import collections; cnt=collections.Counter(); worst=9
for it in range(400):
    c=np.zeros(E)
    for k,(a,b) in enumerate(ed):
        if (a,b)==(0,1): continue
        if a<=1: c[k]=rng.integers(0,6)*(rng.random()<.6)
        elif rng.random()<.45: c[k]=rng.integers(1,3)
    F,_=Fof(c); g=gof(F)
    if g<=0: cnt['g<=0']+=1; continue
    lam,e=member(F); cnt['ok' if lam>g-1e-7 else 'VIOL']+=1; worst=min(worst,(lam-g)/g)
print(cnt,worst)
