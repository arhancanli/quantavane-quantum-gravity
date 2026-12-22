import gc,subprocess,os; from run import *
def cur(): return int(subprocess.run(['ps','-o','rss=','-p',str(os.getpid())],capture_output=True,text=True).stdout)>>10
rng=np.random.default_rng(1); G,P=[(norm(G),P) for G,P in PUBG][8]; cb=cube(6,P); c=cb.embed(G,rng); print('start',cur(),flush=True)
for k in range(300): cb.S(c)
print('300 mincut rounds',cur(),flush=True)
h=newlp(); [h.addVar(0,1) for _ in range(200)]; h.changeColsCost(200,np.arange(200,dtype=np.int32),-rng.random(200))
def rows(k):
    for _ in range(k): i=np.sort(rng.permutation(200)[:40]).astype(np.int32); h.addRow(-inf,float(rng.random()*5),40,i,np.ones(40))
for k in range(60): rows(20); h.run(); x=np.array(h.getSolution().col_value)
print('60 lp runs, 1200 rows',cur(),flush=True)
for k in range(60): h.deleteRows(20,np.arange(20,dtype=np.int32)); rows(20); h.run()
print('60 more with row deletion',cur(),flush=True)
for k in range(60): h.changeRowBounds(3,-inf,float(k)); h.run()
print('60 reruns',cur(),flush=True)
for k in range(300): x=np.array(h.getSolution().col_value); y=h.getSolution().row_dual
print('300 getSolution',cur(),flush=True); del h; gc.collect(); print('after delete',cur(),flush=True)
