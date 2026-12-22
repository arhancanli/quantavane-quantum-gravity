import sys; from t2 import *
rng=np.random.default_rng(int(sys.argv[1])); n,W=build(7,*G7,dict(zip('ABCDEFGO',range(8)))); G=gr(n,W,7); t=time.process_time()
hs=[]
for q in k4pats()[:int(sys.argv[2])]:
    i=[]; r=decide(G,6,None,0,q,rng,grow=0,info=i); hs.append(round(r[0],4))
print('G7 on K4 patterns h',hs,i,f'{time.process_time()-t:.1f}s cpu',flush=True)
t=time.process_time(); info=[]; tend=time.time()+float(sys.argv[3])
try: r=decide(G,6,None,0,[63],rng,grow=14,info=info,tend=tend); z=r[3]; print('G7 grown: h',round(r[0],4),r[6],'support',[format(r[1].P[i],'06b') for i in range(r[1].m) if z[i]>1e-7],f'{time.process_time()-t:.1f}s cpu')
except TimeoutError: print('timeout')
print(info,f'{time.process_time()-t:.1f}s cpu')
