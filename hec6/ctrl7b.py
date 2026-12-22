import rt; from colgen import colgen
P=__import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
S=[0]+list(map(int,open(P).read().split('\n')[2].split(','))); g=S[1]+S[2]-S[3]; d=colgen([2*x-g*y for x,y in zip(S,rt.bell(7,0,1))],7,add=30,tlimit=45); print('CONTROL row 1 S-Bell',{k:v for k,v in d.items() if k!='sol'})
