import numpy as np
from bellx import entropies, cutmat
def target(N,n,W):
    I=cutmat(N,n); S,_=entropies(N,n,W,I); S=[float(round(float(x),6)) for x in S]; g=(S[1]+S[2]-S[3])/2
    return S,g,[0]+[S[m]-(g if (m&1)!=(m>>1&1) else 0) for m in range(1,1<<N)]
