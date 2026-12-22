import pickle,json; import rt; from colgen import some_types; from colgen2 import colgen2; from exact39 import check
for n,f in (('float input, rt.types',lambda: rt.types([0]+[1.5]*63,6)),('float input, some_types',lambda: some_types([0]+[1.5]*63,6,100))):
    try: f(); print(n,'BAD: accepted')
    except Exception as e: print(n,'refused:',e)
print('SSA broken:',colgen2([0]+[1]*62+[5],6)['status'])
for k in ('DF','EF'): U=pickle.load(open(f'data/cand_{k}.pkl','rb'))[3]; d=colgen2(U,6,tlimit=30); print(k,d['status'],check(U,d['sol']))
try: check([0]+[1]*63,d['sol']); print('BAD: wrong target accepted')
except ValueError as e: print('wrong target refused:',e)
n=0
for l in open('referee_method/certs4_1.jsonl'):
    c=json.loads(l); c=c.get('cert',c); T=c.get('target'); 
    if not T or n>=9: continue
    n+=1; N=c['N']; d=colgen2(T,N,tlimit=20); print('outside, 4 parties' if N==4 else N,d['status'],'types',d.get('types'),round(d.get('sec',0),1),flush=True)
