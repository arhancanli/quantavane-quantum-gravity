"""verify_cert.py with the input checks it lacks (referee, 22 Dec 2026). usage: verify_hard.py cert.json [expected_target.json]; exit code 0 only if every check passes."""
import sys, os, json; H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(H,'method')); import verify_cert as VC
def hard(c, expected=None):
    I=lambda x: type(x) is int; N,T,o=c['N'],c['target'],c['purifier']
    if not (I(N) and 2<=N<=7 and I(o) and 0<=o<=N): return False,'N or purifier out of range'
    if not (type(T) is list and len(T)==1<<N and all(I(x) and x>=0 for x in T) and T[0]==0): return False,'target must be 2^N non-negative integers with entry 0 equal to 0'
    if expected is not None and T!=expected: return False,'certificate is for another vector'
    if not all(k==str(int(k)) and 1<=int(k)<1<<N and I(a) and a>=0 for k,a in c['alpha'].items()): return False,'alpha: region or coefficient out of range'
    n=len(c['labels'])
    if not all(len(t)==3 and I(t[0]) and 1<=t[0]<1<<N and I(t[1]) and t[1]>=0 and 0<=int(t[2],16)<1<<n for t in c['cuts']): return False,'cut: region, weight or side out of range'
    try: return VC.verify(c)
    except ValueError as e: return False,str(e)
if __name__=='__main__':
    ok,why=hard(json.load(open(sys.argv[1])),json.load(open(sys.argv[2])) if len(sys.argv)>2 else None); print('VALID' if ok else 'INVALID',why); sys.exit(0 if ok else 1)
