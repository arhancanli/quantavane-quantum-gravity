"""Published seven-party facets (2611.21726 B.3): controls first (facet valid; facet minus Bell part must be negative somewhere), then each facet
with one of its six other terminals emptied, Bell part removed: is it still valid? One LP each, resumable JSONL."""
import sys,json,os,time; sys.path.insert(0,'../../lcc'); from lcc_test import parse; from genc import *; import pc
_new=pc.newlp
def newlp():
    h=_new(); h.setOptionValue('time_limit',900.0); h.setOptionValue('simplex_iteration_limit',10**7); return h
pc.newlp=newlp
tex=open(__import__('os').environ['QG_ROOT']+'/external/czech/x/supplementary.tex').read(); FA=parse(tex[tex.index('label{app:facet-examples}'):]); O='CDEFGO'; F=64
def conv(q):
    out={}
    for J,c in q.items():
        J=set(J) if 'B' not in J else set('ABCDEFGO')-set(J); r=sum(1<<i for i,x in enumerate(O) if x in J)+(0 if 'A' in J else F); out[r]=out.get(r,0)+c
    return {r:c for r,c in out.items() if c}
done={tuple(json.loads(l)['k']) for l in open('facets49.jsonl')} if os.path.exists('facets49.jsonl') else set(); T0=time.time()
W=['5ACDE 4BCDF 4BCEG 5ACFG > 4B 2ADE 3ACEF 2BCDEF 1ACDG 2AFG 2BCEFG','4ABCE 7ACEF 6BDEF 6BCEG 5ADEG > 1A 5B 3ACE 1ACDE 3BCDE 2BCDEF 1BCG 1DG 1ADG 3ABCEG 1ACFG 1BCFG 2ADFG 1BDFG',
 '8ABDE 12ACEF 10BDEF 8BCEG 10ADEG > 8B 6ADE 2BCDE 2ACF 2AEF 2BEF 4ABDEF 4BCDEG 6ACFG 2BCFG 2BDFG 2AEFG','5ACDE 4ABDF 6BCDF 4BCEG 5ACFG > 4B 1BCD 2ACE 1BCF 2ADF 4ABCDF 1ADEF 2BDEF 2ACG 1ADFG 2BDFG',
 '5ACDE 4BCDF 4BCEG 5ACFG > 4B 2AC 1ACDF 1BCEF 1ADEF 2AEG 1BDEG 2AEFG 2BCEFG','7ACDE 7BCDF 9BCEG 8ACFG 6CEFG > 7B 1CE 2ACE 3ACEF 1BCEF 1ADEF 2BDEF 3AEG 4CFG 1ACDFG 3AEFG 1BEFG 5BCEFG',
 '7ACDE 9BCDF 7BCEG 8ACFG 6CDFG > 7B 1CD 2ACD 3ADF 3ACDG 1BCDG 1ADEG 2BDEG 4CFG 3ADFG 1BDFG 5BCDFG 1ACEFG']
import re
def wit(s):
    l,r=s.split('>'); f=lambda z,g:{frozenset(a[1]):g*int(a[0]) for a in re.findall(r'(\d+)([A-Z]+)',z)}; q=f(l,1)
    for k,v in f(r,-1).items(): q[k]=q.get(k,0)+v
    return q
FA=FA+[wit(s) for s in W]
jobs=[(i,'valid') for i in range(7,14)]+[(i,'minusbell') for i in range(7,14)]+[(i,v) for i in range(7) for v in range(6)]
for i,w in jobs:
    if (i,w) in done or time.time()-T0>float(sys.argv[1]): continue
    q=conv(FA[i]); n=6
    if w=='minusbell': q=bellpart(q,6)
    elif w!='valid': q=bellpart(empty(q,6,w),5); n=5
    t=time.time()
    try: r=valid(q,n,tend=time.time()+1200); v=float(r[0]); o=dict(k=(i,w),val=round(v,6),extra=str(r[1:])[:80] if not hasattr(r[1],'nv') else [r[1].nv,r[1].M],sec=round(time.time()-t,1))
    except Exception as e: o=dict(k=(i,w),err=repr(e)[:100],sec=round(time.time()-t,1))
    open('facets49.jsonl','a').write(json.dumps(o)+'\n'); print(o,flush=True)
print('PASS DONE',flush=True)
