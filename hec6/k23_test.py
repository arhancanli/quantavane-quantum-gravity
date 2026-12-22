import pickle,numpy as np,highspy; from colgen2 import CG
U,q=pickle.load(open('lane3/k23_sol.pkl','rb')); c=CG(U,6); st=c.solve(20); print('status',st,'lo',c.lo,'up',round(c.up,5),'max w',c.w.max(),'targets max',max(U),'singles',[U[1<<i] for i in range(6)])
S=np.array(c.S[1:],float); D=c.D@c.w; print('designated cut minus S: min',(D-S).min(),'max',(D-S).max()); v,r=c.separate(c.w); print('violated cuts',len(v),'ratio',r)
d=CG(U,6).run(40); print({k:v for k,v in d.items() if k!='sol'})
import inspect,colgen2
src=inspect.getsource(colgen2); old=src.replace("if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: st='timeout'; break","pass"); assert old!=src
ns={'__name__':'old'}; exec(compile(old,'old','exec'),ns); e=ns['CG'](U,6); st=e.solve(20); print('WITHOUT the status check:',st,'lo',e.lo,'max w',e.w.max(),'designated minus S max',(e.D@e.w-np.array(e.S[1:],float)).max())
