import sys; fn=sys.argv[1]; nn=sys.argv[2]; sys.argv=['x','0','0',nn,'hec5']
exec(open('split9.py').read().split("if __name__=='__main__'")[0])
v=np.load(fn); c,w=v[:E],v[E:]
nm=['A','B']+[str(i+1) for i in range(5)]+['x','y','z','u','v'][:n]
F,_=Fof(c); g=(F[0]+F[31]-w.sum())/2; d,e=member(F,g); print('d',d,'g',g,'ok',ok(c,w))
s=min(x for x in c if x>1e-6)
for (a,b),q in zip(ed,c):
    if q>1e-7: print(nm[a]+'-'+nm[b],round(q/s,4),end='; ')
print(); print('w',(w/s).round(4)); print('F-g',{format(X,'05b')[::-1]:float(round((F[X]-g)/s,3)) for X in range(32)})
k=min(abs(x) for x in e if abs(x)>1e-6); print('e',{format(X,'05b')[::-1]:float(round(e[X]/k,3)) for X in range(32) if abs(e[X])>1e-7},'beta',round(e.sum()/k,4))
