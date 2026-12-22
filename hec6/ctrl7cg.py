import rt,sys; from colgen import colgen
P=__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'; L=open(P).read().split('\n')
for i in (1,0):
    S=[0]+list(map(int,L[1+i].split(','))); g=S[1]+S[2]-S[3]; T=[2*x-g*y for x,y in zip(S,rt.bell(7,0,1))]
    for n,V in (('S (expect realisable)',S),('S-Bell (expect not)',T)):
        d=colgen(V,7,add=20,tlimit=50); print('row',i,n,{k:(round(v,4) if isinstance(v,float) else v) for k,v in d.items() if k!='sol'},flush=True)
