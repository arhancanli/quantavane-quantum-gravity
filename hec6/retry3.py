import json; from colgen import colgen; from exact39 import check
for b in json.load(open('data/merge_unsettled_1000.json')):
    d=colgen(b[3],6,tlimit=45,limit=6000,zmax=250); print('retry',{k:v for k,v in d.items() if k!='sol'},'exact',d['status']=='realisable' and check(b[3],d['sol']),flush=True)
