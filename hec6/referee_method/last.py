import sys,os,json,random; D=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[D,os.path.dirname(D)]
import attack, onelabel; from verify_hard import hard; VC=attack.VC
seen=[]; real=VC.verify
for f in ('ghz4','ghz7','row1_minus_bell'): seen.append(json.load(open(f'{D}/../method/cert_{f}.json')))
seen+=[json.loads(l) for l in open(D+'/certs4_1.jsonl')]; print('hard verifier accepts',sum(hard(c)[0] for c in seen),'of',len(seen),'good certificates')
got=[]
def tri(c):
    try: r=hard(json.loads(json.dumps(c)))
    except Exception as e: r=('crash',str(e))
    got.append(r); return r
attack.tri=tri; attack.C(); print('hard verifier accepts',sum(r[0] is True for r in got),'of',len(got),'malformed or false ones')
G=[0]+[1]*15; print('control: one-label LP on GHZ4 (outside the cone)',onelabel.test([0]+[int(J&7!=0) if 0 else int((J&7)!=0) for J in range(1,16)],4)[:2],'GHZ5',onelabel.test(G,4)[:2])
rg=random.Random(9); n=h=0
for t in range(400):
    S=[0]*32
    for _ in range(rg.randint(1,3)): S=[a+b for a,b in zip(S,onelabel.star([rg.choice((0,1,1,1,2)) for _ in range(6)],5))]
    k=len(attack.lab(S,5))
    if 8<=k<=45 and n<25: n+=1; v=onelabel.test(S,5); h+=v[1]>0; v[1]>0 and print('N=5 hit',S,v)
print('RESULT N=5 realisable vectors',n,'with a certificate that survives every single label',h)
