"""usage: python3 check_examples.py [example_four.json [example_three.json]]     exit code 0 only if everything holds
For each file: all hypotheses of the proposition of Section 6 (so the inequality is valid), the value 2 on the Bell pair AB, the negative
regions pairwise incomparable, and on the listed graph I(A:B) = 2 and equality. So the inequality minus I(A:B) is -2 there."""
import json, os, sys, itertools
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from mincut import mincut
a = sys.argv[1:] + [None]*2
for k, x in enumerate(('example_four.json', 'example_three.json')):
    d = json.load(open(a[k] or os.path.join(D, x))); m, n, z, b, p = (d[s] for s in 'mnzbp'); T = range(len(d['labels'])); q = 1 << m; lab = d['labels']
    assert len(z) == m and len(b) == len(p) == len(d['Z']) == n and all(type(v) is int and v >= 0 for v in z+b+sum(p, []))
    assert all(len(f) == q and f[0] == 0 and f[-1] == b[i] and max(f) <= b[i] for i, f in enumerate(p)), 'values at A or B'
    for x0 in range(q):
        for i in range(m):
            if not x0 >> i & 1: assert sum(abs(f[x0]-f[x0 | 1 << i]) for f in p) <= z[i], ('Lipschitz condition fails', x0, i)
    assert d['X'] == [[t for t in T if lab[t] >> i & 1] for i in range(m)], 'X_i'
    assert d['d'] == [sum(b[i]-p[i][lab[t]] if t in d['Z'][i] else p[i][lab[t]] for i in range(n)) for t in T], 'd_q'
    assert all(set(u)-set(v) and set(v)-set(u) for u, v in itertools.combinations(d['Z'], 2)), 'not incomparable'
    assert sum(z)-sum(b) == 2
    assert all(bin(u ^ v).count('1') == 1 for u, v, w in d['cube_edges']); par = {'A': q-1, 'B': 0, **{t: q+t for t in T}}
    ed = d['cube_edges'] + [[lab[t], q+t, 1] for t in T]; S = lambda R: mincut(q+len(lab), ed, [par[r] for r in R], [par[r] for r in par if r not in R])[0]
    left = sum(z[i]*S(['A']+d['X'][i]) for i in range(m)) + sum(d['d'][t]*S([t]) for t in T); right = sum(b[i]*S(['A']+d['Z'][i]) for i in range(n))
    sa, sb, sab = S(['A']), S(['B']), S(['A', 'B'])
    assert sa+sb-sab == 2 and left == right and [sa, sb, sab, left] == d['S_A,S_B,S_AB,both_sides'], (sa, sb, sab, left, right)
    print(os.path.basename(a[k] or x), ': valid; Bell value 2;', n, 'incomparable negative regions;', len(lab)+1, 'parties and purifier; S(A), S(B), S(AB) =', sa, sb, sab, '; both sides', left)
print('ACCEPTED')
