import pickle,glob,cProfile,pstats,homo; from homo import *; from sweep import *
LIB=[x for f in sorted(glob.glob('lib_*.pkl')) for x in pickle.load(open(f,'rb'))]; rng=np.random.default_rng(5)
cnt=dict(e=0,w=0,ei=0); oe,ow=Stage.extract,Stage.worst
def E2(s,*a,**k): cnt['e']+=1; return oe(s,*a,**k)
def W2(s,*a,**k): cnt['w']+=1; return ow(s,*a,**k)
Stage.extract=E2; Stage.worst=W2
def go():
    for real in ([3,5,6,9,10],[1,2,5,10,12]):
        t=time.time(); r=onestart(real,LIB,rng); print(real,r[:3],round(time.time()-t,1),cnt)
pr=cProfile.Profile(); pr.runcall(go); pstats.Stats(pr).sort_stats('tottime').print_stats(9)
