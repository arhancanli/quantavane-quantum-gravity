import json,sys
for f in sys.argv[1:]:
    d=json.load(open(f)); print(f,'starts',sum(v['starts'] for v in d.values()),'hits',sum(v['HIT'] for v in d.values()))
    for k,v in d.items(): print(k,'|',v['starts'],v['HIT'],v['lost'],v['stuck'],v['last'])
