import json,pickle,sys,time; from colgen import colgen; from multiprocessing import Pool
def job(a): i,T,gap=a; d=colgen(T,6,tlimit=300); return i,gap,d
if __name__=='__main__':
    H=json.load(open('data/climb_1.json')); t=time.time(); out={}
    with Pool(2) as P:
        for i,gap,d in P.imap_unordered(job,[(i,h[2],h[1]) for i,h in enumerate(H)]):
            out[i]=(H[i][2],d); 
            if H[i][0]>=10**6 or d['status']!='realisable': print(i,gap,{k:(round(v,2) if isinstance(v,float) else v) for k,v in d.items() if k!='sol'},flush=True)
    print('all',len(out),'realisable',sum(d['status']=='realisable' for _,d in out.values()),'total sec',round(time.time()-t,1)); pickle.dump(out,open('data/climb1_colgen.pkl','wb'))
