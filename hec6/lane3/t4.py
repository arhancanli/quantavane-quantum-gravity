"""t=4 laboratory: CLAIM(4) is true, yet theta333 with dictator labels resists every single move inside K. What does the extraction look like?"""
import sys; sys.path[:0]=['.','lane3']
import numpy as np, itertools
from bellx import build
from mv import move, fmt
from loops import theta
def merged(top,J,t,extra=0):                           # merge nodes with equal (side,label); balanced fields; extra isolated vertices
    sd,E=top; d=[sum(x in e for e in E) for x in range(len(sd))]; nm=lambda x: ('uv'[sd[x]])+str(J[x].bit_length())
    names={'A':0,'B':1}; names.update({f't{k+1}':k+2 for k in range(t)}); inner=sorted({nm(x) for x in range(len(sd))}); ed=[]
    for x,y in E: ed.append((nm(x),nm(y),1))
    for x,s in enumerate(sd): ed+=[('AB'[s],nm(x),d[x]-1),(nm(x),f't{J[x].bit_length()}',1)]
    inner+= [f'h{i}' for i in range(extra)]; n,W=build(t+1,inner,ed,names); return n,W,['A','B']+[f't{k+1}' for k in range(t)]+inner
if __name__=='__main__':
    J=[1,1,2,4,2,8,4,8]
    for ex in (0,1,2):
        n,W,lab=merged(theta((3,3,3)),J,4,ex)
        if ex==0: print('graph:',' '.join(f'{lab[i]}-{lab[j]}:{W[i,j]:g}' for i in range(n) for j in range(i+1,n) if W[i,j]))
        d,g,S,info=move(5,n,W,cost=(lambda p,w,up: 1.0)); print('extra',ex,'g',g,'move:',fmt(d,info,lab) if d is not None else None,flush=True)
        if d is not None: break
