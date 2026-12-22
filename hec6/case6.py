import json,sys; from colgen2 import colgen2; from exact39 import check
U=json.load(open('data/case6.json')); sd=int(sys.argv[1]); d=colgen2(U,6,tlimit=75,limit=6000,seed=sd,verbose=True); print('SEED',sd,{k:v for k,v in d.items() if k!='sol'},'exact',d['status']=='realisable' and check(U,d['sol']),flush=True)
