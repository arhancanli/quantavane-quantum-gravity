import json,glob; from colgen2 import colgen2; from exact39 import check
for f in ('data/solo_3001.jsonl','data/solo_3002.jsonl'):
    for l in open(f):
        r=json.loads(l)
        if r['U'] if 'U' in r else None:
            for sd in (11,12,13,14):
                d=colgen2(r['U'],6,tlimit=60,seed=sd); e=check(r['U'],d['sol']) if d['status']=='realisable' else None; print('redo',r['status'],'types',r['types'],'seed',sd,d['status'],'exact',e,round(d['sec'],1),flush=True)
                if e: break
