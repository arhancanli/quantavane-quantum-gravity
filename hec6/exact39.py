"""Exact check of the 39 colgen graphs: round weights to a common denominator, then integer max-flow (own Dinic) for all 63 regions."""
import pickle,sys; import numpy as np, highspy
src=open('verify_flow.py').read().split('import itertools,sys')[0]; exec(src)
def vertex_solution(d):                                    # re-solve on the stored cuts for a basic (rational, sparse) point
    E,V=d['E'],d['T']; m=len(E); q=63; Ei=np.array([e[0] for e in E]); Ej=np.array([e[1] for e in E]); return E,V
def check(target,d):
    E,V=d['E'],d['T']; w=np.asarray(d['w']); S=d['S']
    import rt                                                  # 22 Dec audit: the graph must realise the TARGET, up to renaming the purifier
    tg=[0]+list(target) if len(target)==63 else list(target)
    if not any(list(S)==(tg if o==6 else rt.swap_purifier(tg,6,o)) for o in range(7)): raise ValueError('graph belongs to another target')
    for D in list(range(1,121))+[144,168,180,240,360,420,720,840,1260,2520]:
        z=np.rint(w*D).astype(np.int64)
        if np.abs(w*D-z).max()>2e-3: continue
        ed=[(E[i][0],E[i][1],int(z[i])) for i in np.nonzero(z)[0]]; tid=d['tid']
        ok=all(maxflow(len(V),ed,[tid[i] for i in range(6) if m>>i&1],[tid[i] for i in range(7) if not(i<6 and m>>i&1)])==D*S[m] for m in range(1,64))
        if ok: return D,len(ed)
    return None
if __name__=='__main__':
    P=pickle.load(open('data/climb1_colgen.pkl','rb')); good=[];bad=[]
    for i,(T,d) in sorted(P.items()):
        r=check(T,d['sol']); (good if r else bad).append((i,r))
    print('exact integer graphs',len(good),'of',len(P),'| denominators',sorted({r[0] for _,r in good}),'| not rationalised',[i for i,_ in bad])
