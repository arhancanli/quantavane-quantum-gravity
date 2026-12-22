import sys; fn=sys.argv[1]; nn=sys.argv[2]; sys.argv=['x','0','0',nn,'hec5']
exec(open('split8.py').read().split("if __name__=='__main__'")[0])
c=np.load(fn); 
nm=['A','B']+[str(i+1) for i in range(5)]+['x','y','z','u','v'][:n]
# simplify: try to clean by re-optimising with random sparse objective at fixed e: just print rational
F,_=Fof(c); d,e=member(F); print('d',d,'g',gof(F))
s=min(x for x in c if x>1e-6)
for (a,b),v in zip(ed,c):
    if v>1e-7: print(nm[a]+'-'+nm[b],round(v/s,4),end='; ')
print(); print('w',np.round(wof(F)/s,4)); print('F-g',{format(X,'05b')[::-1]:round((F[X]-gof(F))/s,3) for X in range(32)})
k=min(abs(x) for x in e if abs(x)>1e-6); print('e',{format(X,'05b')[::-1]:round(e[X]/k,3) for X in range(32) if abs(e[X])>1e-7},'beta',round(e.sum()/k,4))
