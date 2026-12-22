"""test version of the kernel: profile five decisions, then 6 minutes of 4 workers (2 control, 4 rest)"""
import re; s=open('kaggle/run.py').read()
s=s.replace("((1500,8100,300) if TPU else (4500,19800,420))","(180,420,90)").replace("    seed=int(os","    PROFILE(); seed=int(os",1)
s=s.replace("QUICK=os.environ","""def PROFILE():
    rng=np.random.default_rng(1); PG=[(norm(G),P) for G,P in PUBG]
    for sd in (8,3,5,12,20):
        G,P=PG[sd]; info=[]; t=time.time(); lg=[]
        try:
            for th in (1.0,0.0): r=decide(G,6,sd%6,th,P,rng,grow=6,tend=time.time()+25,info=info); info.append((th,round(float(r[0]),4),r[6],round(time.time()-t,2)))
        except TimeoutError: info.append('timeout')
        except Exception as e: info.append(repr(e))
        print(sd,[tuple(float(y) if hasattr(y,'item') else y for y in x) if isinstance(x,tuple) else x for x in info],f'{time.time()-t:.1f}s',flush=True)
    c=[0,0,0]; t=time.time()
    while time.time()-t<20:
        g=cubestart(rng)
        if g is None: c[2]+=1; continue
        G,n,P=g; r=decide(G,n,None,0,P,rng,grow=0); c[int(r[0]<-TOL)]+=1
    print('B draws: none, failing, bad',c,flush=True)
QUICK=os.environ""",1)
assert '(180,420,90)' in s and 'PROFILE(); seed' in s; import os; os.makedirs('kaggle/test',exist_ok=True); open('kaggle/test/run.py','w').write(s)
