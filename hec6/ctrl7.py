import sys; import rt; from inout import inout
P=__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
i=int(sys.argv[1]); S=[0]+list(map(int,open(P).read().split('\n')[1+i].split(','))); I=S[1]+S[2]-S[3]
for name,V in (('S minus Bell (expect not)',[(2*x-I*y) for x,y in zip(S,rt.bell(7,0,1))]),('S itself (expect realisable)',S)):
    st,W,Ty=rt.best_types(V,7,20000); print(i,name,st,len(Ty or []),flush=True); d=inout(W,7,Ty,tlimit=1700,verbose=True); print('RESULT',i,name,d['status'],d['lo'],d['up'],d['it'],round(d['sec'],1),flush=True)
