"""Builds kaggle_42/push/run.py: one private file with the solver, the label lister and a random sample of the public catalogue."""
import base64,lzma,json,random,re,os
B=__import__('os').environ['QG_ROOT']+'/hec6/'; F={}
for f in ('ntypes_partial.cpp','colgen.py','colgen2.py','rt.py','inout.py'): F[f]=open(B+f).read()
F['rt.py']=re.sub(r"(?m)^HERE=.*$","import os\\nHERE=os.path.dirname(os.path.abspath(__file__))+'/'",F['rt.py'])
F['mf.py']=open(B+'verify_flow.py').read().split('import itertools,sys')[0]
F['colgen2.py']=F['colgen2.py'].split("if __name__=='__main__':")[0]; F['colgen.py']=F['colgen.py'].split("if __name__=='__main__':")[0]; F['inout.py']=F['inout.py'].split("if __name__=='__main__':")[0]
assert not any(re.search(r'/Users|arhan|quantavane',v) for v in F.values()),[k for k,v in F.items() if re.search(r'/Users|arhan|quantavane',v)]
C=[dict(J=o['J'],U=o['U']) for o in json.load(open(B+'kaggle_hunt/t42.json'))]
MAIN=open(B+'kaggle_42/main.py').read(); open(B+'kaggle_42/push/run.py','w').write(MAIN.replace('@@FILES@@',json.dumps(F)).replace('@@CASES@@',json.dumps(C))); print('run.py kB',os.path.getsize(B+'kaggle_42/push/run.py')//1000)
json.dump({"id":"arhancanli12/qv-qg-c42-2212","title":"qv qg c42 2212","code_file":"run.py","language":"python","kernel_type":"script","is_private":True,"enable_gpu":False,"enable_tpu":False,"enable_internet":True,"dataset_sources":[],"competition_sources":[],"kernel_sources":[]},open(B+'kaggle_42/push/kernel-metadata.json','w'),indent=1)
