from fast import *; import json, itertools
# control 1: lane 4's certified graph, 8 terminals
C=Cube(4,[4,11,5,1,6,2,12,8]); txt="0000-0001 0000-0010 0000-1000 0001-0011 0001-0101 0010-0011 0010-0110 0011-0111 0011-1011 0100-0101 0100-0110 0100-1100 0101-0111 0110-0111 1000-1001 1000-1100 1001-1011 1011-1111 1100-1101 1101-1111"
wt={}; 
for e in txt.split(): a,b=e.split('-'); wt[(int(a,2),int(b,2))]=1
wt[(0,4)]=2; wt[(7,15)]=3
c=np.array([wt.get((x,y),0) for x,y,_ in C.ed],float); w=np.ones(8)
for lab in ([4,11,5,1,6,2,12,8],):
    F,U,g,q=C.test(c,w); print('lane4 t=8 graph: g',g,'S(AB)=w',C.ab(c,w)[0],'violation',round(q[0],5))
# control 2: S4-symmetric K4 graphs
C=Cube(4,[3,5,6,9,10,12]); lev=np.array([bin(x).count('1') for x,_,_ in C.ed]); best=[]
for al in itertools.product([0,1,2,3,4],[0,1,2],[0,1,2],[0,1,2,3,4]):
    c=np.array(al,float)[lev]
    for ww in (1,2):
        w=np.ones(6)*ww; F,U,g,q=C.test(c,w)
        if g<=1e-9 or C.ab(c,w)[0]<w.sum()-1e-9 or q is None: continue
        if q[0]>1e-7: best.append((round(q[0]/g,4),al,ww,g))
best.sort(reverse=True); print(len(best),best[:6])
