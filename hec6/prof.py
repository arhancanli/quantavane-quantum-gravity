import json,time,cProfile,pstats; from colgen import colgen
B=sorted(json.load(open('data/merge_unsettled_2000.json')),key=lambda b:b[1]); U=B[0][3]; print('types',B[0][1])
pr=cProfile.Profile(); pr.enable(); d=colgen(U,6,add=16,tlimit=40,limit=6000,zmax=400,verbose=True); pr.disable(); print({k:v for k,v in d.items() if k!='sol'}); pstats.Stats(pr).sort_stats('tottime').print_stats(7)
