import json,rt; from inout import inout
H=[h for h in json.load(open('data/climb_1.json')) if h[0]<10**6]; T=H[22][2]
st,W,Ty=rt.best_types(T,6,20000); print('types',len(Ty),flush=True); d=inout(W,6,Ty,tlimit=5400,verbose=True); print('RESULT 22',d['status'],d['lo'],d['up'],d['it'],round(d['sec']),flush=True)
