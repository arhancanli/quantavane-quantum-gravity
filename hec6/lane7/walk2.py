from walk import *
rng=np.random.default_rng(int(sys.argv[1])); secs=float(sys.argv[2]); kicks=int(sys.argv[3]); t0=time.time(); from collections import Counter
txt="0000-0001 0000-0010 0000-1000 0001-0011 0001-0101 0010-0011 0010-0110 0011-0111 0011-1011 0100-0101 0100-0110 0100-1100 0101-0111 0110-0111 1000-1001 1000-1100 1001-1011 1011-1111 1100-1101 1101-1111"
wt={}
for e in txt.split(): a,b=e.split('-'); wt[(int(a,2),int(b,2))]=1
wt[(0,4)]=2; wt[(7,15)]=3
mini=Counter(); ch=0; down=Counter(); store={}
while time.time()-t0<secs:
    ch+=1; labs=[4,11,5,1,6,2,12,8]; extra=[x for x in range(1,15) if x not in labs]
    c0=np.array([wt.get((x,y),0) for x,y,_ in Cube(4,labs).ed],float)
    add=list(rng.permutation(extra)[:rng.integers(0,4)]); labs=labs+[int(x) for x in add]
    # with extra terminals of random small weight taken with field from A,B: keep pure by adding A/B is impossible on the cube, so start weight 0 and let the seesaw move
    C=Cube(4,labs); w=np.r_[np.ones(8),np.zeros(len(add))]; F,U,g,q=C.test(c0,w); z,P=q[1],q[2]
    if add:
        b=attempt(C,z,P+0,rng,3)
        if b: z,P=b[4],b[5]
    while True:
        ok=False
        for k in rng.permutation(len(labs)):
            nl=labs[:k]+labs[k+1:]; C2=Cube(4,nl); b=attempt(C2,z,proj(P,len(labs),k),rng,kicks); down[len(nl),bool(b)]+=1
            if b: labs=nl; z,P=b[4],b[5]; ok=True; store[canon(4,labs)]=(b[0]/max(b[3],1e-9),labs,b); break
            if time.time()-t0>secs: break
        if not ok or time.time()-t0>secs: break
    mini[(len(labs),canon(4,labs))]+=1
print('chains',ch,'secs',round(time.time()-t0)); print('drops tried (size,success)',dict(down))
for k,v in sorted(mini.items()): print(k[0],[format(x,'04b') for x in k[1]],v)
pickle.dump(store,open(f'walk_{sys.argv[1]}.pkl','wb'))
