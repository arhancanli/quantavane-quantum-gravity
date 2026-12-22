import sys,time; from feas import *
t0=time.process_time()
def nm(c,N): return ''.join(map(str,c))
side,E=graph(cyc(6)); X=[v for v in range(6) if side[v]==0]; Y=[v for v in range(6) if side[v]==1]; C=colourings(E,3)
def tern(m,V):
    a,b,c=[m[v]>0 for v in V]; return {'and2':[a&b,b&c,a&c],'or2':[a|b,b|c,a|c],'maj':[(a&b)|(b&c)|(a&c)],'and3':[a&b&c],'or3':[a|b|c],'xor':[a^b^c],'mino':[~a&~b&~c|0>1] }
tab={}
for c in C:
    f=FG(side,E,3,c); m=f.B[2]; cand={('x',k):v for k,v in tern(m,X).items()}; cand.update({('y',k):v for k,v in tern(m,Y).items()}); base=f.solve(c)[0]; r=[]
    names=[k for k in cand if k[1]!='mino']; 
    for ks in [[n] for n in names]+[[('x','maj'),('y','maj')],[('x','and2'),('y','or2')],[('x','or2'),('y','and2')],names]:
        g=FG(side,E,3,c)
        for k in ks:
            for v in cand[k]: g.add(np.array(v,float))
        val=g.solve(c)[0]
        if val<1e-7: r.append('+'.join(a+b for a,b in ks) if len(ks)<5 else 'ALL')
    print('col',nm(c,3),'edges',E if c==C[0] else '','pairwise',round(base,4),'killed by',r,flush=True)
print('time',round(time.process_time()-t0,1))
