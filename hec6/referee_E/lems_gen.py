def rnd(R,t,k,o):
    n=2+t+k+o; w={}
    KK=[0,1]+list(range(t+2,t+2+k)); O=list(range(2,t+2))+list(range(t+2+k,n))
    for a in range(len(KK)):
        for b in range(a+1,len(KK)):
            if R.random()<.75: w[KK[a],KK[b]]=R.randint(1,5)
    for x in KK:
        for y in O:
            if R.random()<.35: w[min(x,y),max(x,y)]=R.randint(1,2)
    for a in range(len(O)):
        for b in range(a+1,len(O)):
            if R.random()<.3: w[O[a],O[b]]=R.randint(1,3)
    return n,w
