"""usage: python3 check_certificate.py [certificate_Sstar.json [HEC7_NBE_200000_Entropy_Vectors.txt]]   exit code 0 only if everything holds
Checks that 2(S* - b_AB) is not realisable, by the proposition of Section 9.1 with the party B as purifier o. Steps:
1. compute the list Lab of ALL labels with (L1), (L2), (L3) by a complete search and compare it with the list in the file;
2. every set U_k contains the labels of exactly the parties in J_k;
3. inequality (cert1) for all pairs of labels;   4. inequality (cert2).
With the second argument (ancillary file of arXiv:2611.21726, not included here): S* is its second data line, and the number of its vectors on which the
inequality with the coefficients a, b fails is counted. A region is a string of party letters. A label is given by its minimal regions."""
import json, os, sys, itertools
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
D = os.path.dirname(os.path.abspath(__file__)); a = sys.argv[1:]; C = json.load(open(a[0] if a else os.path.join(D, 'certificate_Sstar.json')))
P, o, Sst = 'ABCDEFGO', 'B', C['S']; Q = [p for p in P if p != o]; assert C['o'] == o and len(Sst) == 128 and Sst[0] == 0 and all(type(x) is int for x in Sst)
def ent(S, R):                                       # entropy of a set of parties; the file order names regions without O
    R = set(R)
    if 'O' in R: R = set(P) - R
    return S[sum(1 << P.index(p) for p in R)]
assert ent(Sst, 'A')+ent(Sst, 'B')-ent(Sst, 'AB') == 2
F = [frozenset(c) for k in range(1, 8) for c in itertools.combinations(Q, k)]; pos = {J: i for i, J in enumerate(F)}; n = len(F)
T = [2*(ent(Sst, J) - (('A' in J) != ('B' in J))) for J in F]; val = lambda J: T[pos[J]] if J else 0
up = [[k for k in range(n) if F[j] < F[k]] for j in range(n)]; dn = [[k for k in range(n) if F[k] < F[j]] for j in range(n)]; dis = [[k for k in range(n) if not F[j] & F[k]] for j in range(n)]
sat = [(pos[J], pos[K], pos[J | K]) for J, K in itertools.combinations(F, 2) if not (J <= K or K <= J) and val(J)+val(K) == val(J | K)+val(J & K)]
assert all(val(J)+val(K) >= val(J | K)+val(J & K) for J, K in itertools.combinations(F, 2))
by = [[] for _ in range(n)]
for t in sat:
    for i in t: by[i].append(t)
def assign(x, i, v):                                 # set x_i = v with all consequences; None if impossible
    x = x[:]; todo = [(i, v)]
    while todo:
        i, v = todo.pop()
        if x[i] == v: continue
        if x[i] is not None: return None
        x[i] = v; todo += [(k, 1) for k in up[i]] + [(k, 0) for k in dis[i]] if v else [(k, 0) for k in dn[i]]
        for j, k, u in by[i]:                        # (L3): x_u = max(x_j, x_k); the other cases follow from (L1)
            if x[u] == 1 and x[j] == 0: todo.append((k, 1))
            if x[u] == 1 and x[k] == 0: todo.append((j, 1))
    return x
Lab = []; stack = [[None]*n]
while stack:
    x = stack.pop()
    if None not in x: Lab.append(tuple(x)); continue
    i = x.index(None); stack += [y for y in (assign(x, i, 0), assign(x, i, 1)) if y]
listed = [tuple(int(any(set(m) <= J for m in lab)) for J in F) for lab in C['labels']]
assert len(set(listed)) == len(listed) and set(listed) == set(Lab), 'list of labels is not complete or not correct'
term = {p: listed.index(tuple(int(p in J) for J in F)) for p in P}                             # B gets the label 0
al = [0]*n
for J, v in C['a'].items(): assert type(v) is int and v >= 0; al[pos[frozenset(J)]] = v
cuts = [(frozenset(c['J']), c['b'], set(c['U'])) for c in C['cuts']]
for J, b, U in cuts:
    assert J in pos and type(b) is int and b >= 0 and U <= set(range(len(listed)))
    assert all((term[p] in U) == (p in J) for p in P), 'a set U does not separate the right parties'
N = len(listed); pairs = tight = 0; vec = [[b if i in U else 0 for _, b, U in cuts] for i in range(N)]; w = [[al[j]*x[j] for j in range(n) if al[j]] for x in listed]
for i, k in itertools.combinations(range(N), 2):
    l = sum(abs(s-t) for s, t in zip(vec[i], vec[k])); r = sum(abs(s-t) for s, t in zip(w[i], w[k])); assert l <= r, ('contraction fails', i, k, l, r); pairs += 1; tight += l == r
between = lambda u, x, y: all(min(s, t) <= v <= max(s, t) for v, s, t in zip(u, x, y))
need = sum(not any(between(listed[h], listed[i], listed[k]) for h in range(N) if h not in (i, k)) for i, k in itertools.combinations(range(N), 2))
right = sum(b*val(J) for J, b, _ in cuts); left = sum(al[pos[J]]*val(J) for J in F); assert right > left, ('no contradiction', right, left)
print('labels', N, '; pairs', pairs, '(tight', tight, ', without a label between:', need, '); regions with a > 0:', sum(v > 0 for v in al), '; sets U:', len(cuts), ';', right, '>', left)
if len(a) > 1:
    co = [0]*128
    for J in F:
        R = set(P)-J if 'O' in J else J; co[sum(1 << P.index(p) for p in R)] += al[pos[J]] - sum(b for K, b, _ in cuts if K == J)
    bad = tot = 0; nz = [(i, c) for i, c in enumerate(co) if c]
    with open(a[1]) as fh:
        next(fh)
        for line in fh:
            if not line.strip(): continue
            v = [0]+[int(x) for x in line.split(',')]; tot += 1
            if tot == 2: assert v == Sst, 'S* is not the second data line'
            bad += sum(c*v[i] for i, c in nz) < 0
    print('S* is the second data line; the inequality fails for', bad, 'of', tot, 'vectors of the file')
print('ACCEPTED')
