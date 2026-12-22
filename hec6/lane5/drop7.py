"""Exact side check: the published graph G7 with one of its six other terminals turned into an ordinary vertex (integer entropies), Bell part removed, colgen2."""
import sys,time; sys.path.insert(0,'..'); import numpy as np; from bellx import build,G7,cutmat,entropies
from colgen2 import colgen2
from exact39 import check
for v in sys.argv[1]:
    L=[x for x in 'ABCDEFGO' if x!=v]; inner,ed=G7; n,W=build(6,inner+[v],ed,dict(zip(L,range(7)))); S,_=entropies(6,n,W,cutmat(6,n)); S=[int(round(x)) for x in S]; g=S[1]+S[2]-S[3]
    U=[0]+[2*S[m]-g*((m&1)!=(m>>1&1)) for m in range(1,64)]; d=colgen2(U,6,tlimit=25); print('G7 without terminal',v,'I(A:B)=',g,{k:x for k,x in d.items() if k!='sol'},'exact graph',d['status']=='realisable' and check(U,d['sol']),flush=True)
