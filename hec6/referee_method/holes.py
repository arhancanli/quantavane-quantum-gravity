"""Hostile referee, part 3: wrong-verdict paths of colgen2 when the label program fails. Target: a star with five unit legs... realisable by construction."""
import sys, os, stat, tempfile; H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,H)
import rt; from colgen2 import colgen2
S=[0]+[min(a,5-a) for a in (bin(J).count('1') for J in range(1,16))]; S=[0]+[min(a,6-a) for a in (sum((2,1,1,1)[i] for i in range(4) if J>>i&1) for J in range(1,16))]
sh=lambda d: {k:v for k,v in d.items() if k!='sol'}
print('star 2,1,1,1,1 as integers      ',sh(colgen2(S,4,30)))
print('same vector written as floats   ',sh(colgen2([float(x) for x in S],4,30)))
old=rt.HERE; d=tempfile.mkdtemp()+'/'
open(d+'ntypes_partial','w').write(f'#!/bin/sh\nif [ -e {d}once ]; then exec {old}ntypes_partial "$@"; fi\ntouch {d}once; kill -9 $$\n'); os.chmod(d+'ntypes_partial',0o755); rt.HERE=d
print('label program killed once (of 5)',sh(colgen2(S,4,30)))
rt.HERE=old
big=[1100*x for x in S]                                  # entropies above 1000
print('star times 1100                 ',sh(colgen2(big,4,30)))
from inout import inout
W,T=rt.best_types(big,4)[1:]
dd=inout(W,4,T,30); print('inout on star times 1100        ',dd['status'],dd['lo'],dd['up'])
