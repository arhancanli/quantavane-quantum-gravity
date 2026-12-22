"""Control for thmL_steps.py: with TWO chains the same formulas must break on the data of QG1_LANE2.md, 'Where it stops' (a):
4-cube, z_i = 1, p_1(13) = p_2(12) = n(23) = 4/3, all other inner values 1/3, ends 0 at B; at A p_k = b_k, n = 0. Exact fractions."""
from fractions import Fraction as Q
import sys; sys.argv=['x']; src=open('thmL_steps.py').read().split('\ndef run')[0]; exec(src)
m=4; n_=16; F=15; V=range(16); t=Q(1,3); ONE=Q(1)
lab=lambda s:sum(1<<(int(c)-1) for c in s)
for bk in (Q(1,3),Q(2,3)):
    p1=[t]*16; p2=[t]*16; n=[t]*16; p1[0]=p2[0]=n[0]=n[F]=Q(0); p1[F]=p2[F]=bk; p1[lab('13')]=p2[lab('12')]=n[lab('23')]=Q(4,3)
    zz=[Q(bin(x).count('1')) for x in V]
    H=all(abs(p1[x]-p1[x|1<<i])+abs(p2[x]-p2[x|1<<i])+abs(n[x]-n[x|1<<i])<=1 for x in V for i in range(4) if not x>>i&1)
    f1=env(m,zz,p1); tau=[zz[x]-f1[x] for x in V]; x=lab('123')
    print('b_k =',bk,'| (H) holds:',H,'| f1(123)+p2-hull lower bound+n(23) vs z(123):',max(p1[y] for y in V if y&x==y)+max(p2[y] for y in V if y&x==y)+max(n[y] for y in V if y&x==y),'>',zz[x])
    f2=env(m,tau,p2); left=[tau[y]-f2[y] for y in V]
    print('   room z-f1-f2 >= n everywhere (two chains):',all(left[y]>=n[y] for y in V),'worst',min(left[y]-n[y] for y in V),'at',[y for y in V if left[y]-n[y]==min(left[u]-n[u] for u in V)])
    g=env(m,zz,p1); print('   same data, one chain p1 with n: room z-f1 >= n everywhere:',all(zz[y]-g[y]>=n[y] for y in V))
