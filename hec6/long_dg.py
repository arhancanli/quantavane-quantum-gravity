import pickle; import rt
T=pickle.load(open('data/cand_DG.pkl','rb'))[3]
st,W,Ty=rt.best_types(T,6,20000); d=rt.lp(W,6,Ty,tlimit=1500,maxit=5000)
print('DG',{k:d.get(k) for k in('status','obj','it','types','edges','sec')},flush=True); pickle.dump(d,open('data/cand_DG_long.pkl','wb'))
