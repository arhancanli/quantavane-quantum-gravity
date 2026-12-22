"""Coordinator's check of lane 4: (1) the N=4, t=8 counterexample typed from the text of QG1_LANE4.md, all cuts enumerated, integers;
(2) the filling step of Theorem D on random data, exact. Own code, standard library + numpy integers."""
import numpy as np, random, itertools
X=['123','145','0246','167']; z=[4,3,3,4]; Z=['0467','1356','0237','0245']; b=[2,5,3,2]; d=[4,4,0,4,0,4,4,1]
P=['0001102221112222','0111000102152225','0302130322221323','0021122201110222']; P=[[int(c) for c in s] for s in P]
lab={0:0b0100,1:0b1011,2:0b0101,3:0b0001,4:0b0110,5:0b0010,6:0b1100,7:0b1000}
E1='0000-0001 0000-0010 0000-1000 0001-0011 0001-0101 0010-0011 0010-0110 0011-0111 0011-1011 0100-0101 0100-0110 0100-1100 0101-0111 0110-0111 1000-1001 1000-1100 1001-1011 1011-1111 1100-1101 1101-1111'
E=[(int(u,2),int(v,2),1) for u,v in (e.split('-') for e in E1.split())]+[(0,4,2),(7,15,3)]
assert all(bin(u^v).count('1')==1 for u,v,_ in E)
print('labels match X_i:',all((str(t) in X[i])==bool(lab[t]>>i&1) for t in lab for i in range(4)))
print('p ends:',all(P[k][0]==0 and P[k][15]==b[k] and max(P[k])<=b[k] for k in range(4)),'| (H):',all(sum(abs(P[k][x]-P[k][x|1<<i]) for k in range(4))<=z[i] for x in range(16) for i in range(4) if not x>>i&1),'| d_tau:',d==[sum(abs(P[k][lab[t]]-(b[k] if str(t) in Z[k] else 0)) for k in range(4)) for t in range(8)],'| pairwise incomparable:',all(set(p)-set(q) and set(q)-set(p) for p,q in itertools.combinations(Z,2)))
inner=np.arange(1<<14); side=np.zeros((1<<14,16),np.int8); side[:,1:15]=(inner[:,None]>>np.arange(14))&1
def S(region):                                             # region: string of parties; A=label 1111, B=label 0000, terminal t pendant on its label
    s=side.copy(); s[:,15]='A' in region; s[:,0]='B' in region; c=sum(w*(s[:,u]!=s[:,v]).astype(int) for u,v,w in E); c=c+sum((s[:,lab[t]]!=int(str(t) in region)).astype(int) for t in lab); return int(c.min())
I=S('A')+S('B')-S('AB'); val=sum(z[i]*S('A'+X[i]) for i in range(4))+sum(d[t]*S(str(t)) for t in range(8))-sum(b[k]*S('A'+Z[k]) for k in range(4))
bell=sum(z)-sum(b); print('I(A:B) =',I,' e(S) =',val,' e(Bell) =',bell,' e(S) - e(Bell)/2 * I =',val-bell*I/2,'(negative = the Bell part cannot be subtracted)')
rg=random.Random(3); bad=0
for _ in range(20000):
    r=rg.randint(1,5); B=[rg.randint(0,6) for _ in range(r)]; f=lambda Q:[min(B[j],max(0,Q-sum(B[j+1:]))) for j in range(r)]; q1,q2=rg.randint(0,sum(B)),rg.randint(0,sum(B)); a1,a2=f(q1),f(q2)
    j0=rg.randint(0,r); t=[B[j] if j>=j0 else 0 for j in range(r)]
    bad+=not(sum(a1)==q1 and sum(abs(x-y) for x,y in zip(a1,a2))==abs(q1-q2) and all((x<=y)==(q1<=q2) or x==y for x,y in zip(a1,a2)) and f(sum(t))==t)
print('filling properties (i)-(iii), 20000 random cases, failures:',bad)
G=0; mn=10**9
def rand_S():                                              # validity of e on random small networks with 10 parties (spot check)
    n=14; W=[(u,v,rg.randint(1,3)) for u in range(n) for v in range(u+1,n) if rg.random()<.35]; pt={c:i for i,c in enumerate('AB01234567')}; k=n-10; a=np.arange(1<<k)
    def s(R):
        x=[np.full(1<<k,int(c in R)) for c in 'AB01234567']+[(a>>i)&1 for i in range(k)]; return int(sum(w*(x[u]!=x[v]).astype(int) for u,v,w in W).min()) if W else 0
    return s
for _ in range(300):
    s=rand_S(); v=sum(z[i]*s('A'+X[i]) for i in range(4))+sum(d[t]*s(str(t)) for t in range(8))-sum(b[k]*s('A'+Z[k]) for k in range(4)); mn=min(mn,v); G+=v<0
print('e on 300 random networks: negative',G,'minimum',mn)
