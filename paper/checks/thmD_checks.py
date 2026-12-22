"""Exact check of the two sharpness examples (three and four incomparable negative regions), written for the paper; prints the data as LaTeX. Integers only."""
import json,sys,os; sys.argv=['x']; os.chdir(os.path.dirname(os.path.abspath(__file__)))
src=open('recheck_json.py').read().split('def ok(')[0]; exec(src)                       # push-relabel max-flow mf(n,edges,A,B)
for name,f in (('four','../../hec6/lane4/cert_4_333_0.json'),('three','../../hec6/lane4/cert_3_355_0.json')):
    d=json.load(open(f)); m,n,z,b,p=d['m'],d['N'],d['z'],d['b'],d['p']; J=[j for j,w in enumerate(d['w']) if w]; lab=[d['labels'][j] for j in J]; sig=[d['sigma'][j] for j in J]; assert all(d['w'][j]==1 for j in J); q=1<<m; t=len(J)
    X=[[j for j in range(t) if lab[j]>>i&1] for i in range(m)]; Z=[[j for j in range(t) if sig[j][k]] for k in range(n)]
    ends=all(p[k][0]==0 and p[k][q-1]==b[k] and all(type(v) is int and 0<=v<=b[k] for v in p[k]) for k in range(n)); H=all(sum(abs(p[k][x]-p[k][x|1<<i]) for k in range(n))<=z[i] for x in range(q) for i in range(m) if not x>>i&1)
    cube=all(bin(u^v).count('1')==1 for u,v,_ in d['edges']); dt=[sum(abs(p[k][lab[j]]-sig[j][k]*b[k]) for k in range(n)) for j in range(t)]
    ed=[tuple(e) for e in d['edges']]+[(lab[j],q+j,1) for j in range(t)]; V=q+t; par={'A':q-1,'B':0,**{j:q+j for j in range(t)}}
    S=lambda R:mf(V,ed,[par[r] for r in R],[par[r] for r in par if r not in R])
    I=S(['A'])+S(['B'])-S(['A','B']); e=sum(z[i]*S(['A']+X[i]) for i in range(m))+sum(dt[j]*S([j]) for j in range(t))-sum(b[k]*S(['A']+Z[k]) for k in range(n)); bell=sum(z)-sum(b)
    inc=all(set(a)-set(c) and set(c)-set(a) for i,a in enumerate(Z) for c in Z[:i]); dist=len({tuple(x) for x in X})==m and not any(x==y for x in X for y in Z)
    st=lambda R:''.join(map(str,R)); print(name,'t',t,'parties',t+2,'ends',ends,'H',H,'cube edges',cube,len(d['edges']),'incomparable',inc,'regions distinct',dist,'| I(A:B)=',I,'e(S)=',e,'e(Bell)=',bell,'| X',[st(x) for x in X],'z',z,'Z',[st(x) for x in Z],'b',b,'d',dt,'labels',lab)
    if name=='three':
        L=[]; L.append(r'$z=('+','.join(map(str,z))+r')$, $b=('+','.join(map(str,b))+r')$, $d_0,\dots,d_9='+','.join(map(str,dt))+r'$.\\[2pt]'); L.append(r'$X_1,\dots,X_6=\{'+r'\},\{'.join(','.join(map(str,x)) for x in X)+r'\}$.\\[2pt]'); L.append(r'$Z_1,Z_2,Z_3=\{'+r'\},\{'.join(','.join(map(str,x)) for x in Z)+r'\}$.\\[2pt]')
        L.append(r'Labels $x_0,\dots,x_9='+','.join(map(str,lab))+r'$.\\[2pt]')
        for k in range(n): L.append(rf'$p_{k+1}$: \texttt{{'+' '.join(''.join(map(str,p[k][i:i+16])) for i in range(0,q,16))+r'}\\'+('[2pt]' if k==n-1 else ''))
        for w in (1,2): L.append(rf'Cube edges of weight ${w}$: '+', '.join(f'{u}--{v}' for u,v,c in d['edges'] if c==w)+r'.\\'+('[2pt]' if w==1 else ''))
        assert all(c in(1,2) for *_,c in d['edges']); open('../example_three.tex','w').write('\n'.join(L)+'\n')
import json
S=json.load(open('row_graph.json'))['S']; assert len(S)==128
open('../vector.tex','w').write('\\\\\n'.join(' '.join(f'{x:2d}'.replace(' ','~') for x in S[i:i+16]) for i in range(0,128,16))+'\n')
