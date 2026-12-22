import sys,os; sys.path.insert(0,'kaggle'); from run import *; import run
run.NW=1; log=lambda **d: print({k:v for k,v in d.items() if k!='G'},flush=True)
facetjob(JOBS.index((int(sys.argv[1]),int(sys.argv[2]))),log,12)
