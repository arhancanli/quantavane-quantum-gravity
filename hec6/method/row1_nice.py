"""Row 1 minus Bell on all 140 labels, cutting planes run on past the first positive bound; then a small-integer certificate. argv: seconds"""
import sys, os, json, time; H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0] = [H, os.path.join(H, 'method')]; os.chdir(H)
import numpy as np, highspy; import rt; from colgen2 import CG; from verify_cert import verify
P = __import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
S = [0]+list(map(int, open(P).read().split('\n')[2].split(','))); g = S[1]+S[2]-S[3]; S = [2*x-g*y for x, y in zip(S, rt.bell(7, 0, 1))]; N = 7; q = 127
C = CG(S, N, 3000); o = next(o for o in range(N, -1, -1) if rt.swap_purifier(S, N, o) == C.S) if C.S != S else N; C.V = sorted(C.Ty); t = time.time()
st = C.solve(float(sys.argv[1]), extra=10**9); print(st, 'lo', C.lo, 'up', C.up, 'cuts', len(C.act), round(time.time()-t), 's', flush=True)
r = np.array(C.S[1:], np.int64); X = np.array([z for (_, z), _ in C.act]).T; J = np.array([a for (a, _), _ in C.act]); U = (X[C.Ei] != X[C.Ej]).astype(np.int64); D = C.D.astype(np.int64); k = len(J)
def lp(cost_a, cost_b):
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1); h.setOptionValue('time_limit', 200.0); inf = highspy.kHighsInf
    for i in range(q): h.addVar(0, inf); h.changeColCost(i, float(cost_a[i]))
    for i in range(k): h.addVar(0, inf); h.changeColCost(q+i, float(cost_b[i]))
    for e in range(len(C.Ei)): c1 = np.nonzero(U[e])[0]; c2 = np.nonzero(D[:, e])[0]; h.addRow(-inf, 0, len(c1)+len(c2), np.r_[c2, q+c1].astype(np.int32), np.r_[-np.ones(len(c2)), np.ones(len(c1))])
    h.addRow(1, 1, q+k, np.arange(q+k, dtype=np.int32), np.r_[-r, r[J]].astype(float)); h.run(); return h.getModelStatus() == highspy.HighsModelStatus.kOptimal, np.array(h.getSolution().col_value)
best = None; rg = np.random.default_rng(1); ca = np.ones(q); cb = np.zeros(k)
for rnd in range(8):                         # reweighted l1: fewer and fewer regions
    ok, x = lp(ca, cb)
    if not ok: print('lp not optimal'); break
    x[x < 1e-9] = 0; al = x[:q]; ca = 1/(al/al.max()+1e-2); s = x[x > 0].min(); hit = None
    for f in range(1, 3000):
        z = np.rint(x*f/s)
        if np.abs(x*f/s-z).max() < 5e-3 and (U@z[q:] <= D.T@z[:q]).all() and z[q:]@r[J] > z[:q]@r: hit = f; break
    print('round', rnd, 'regions left', int((al > 0).sum()), 'cuts', int((x[q:] > 0).sum()), 'integer scale', hit, flush=True)
    if hit:
        a, b = z[:q].astype(int), z[q:].astype(int); g = np.gcd.reduce(np.r_[a, b]); a //= g; b //= g
        c = dict(N=N, target=S, purifier=o, labels=[format(v, 'x') for v in C.V], alpha={str(i+1): int(a[i]) for i in range(q) if a[i]}, cuts=[[int(J[i]+1), int(b[i]), format(sum(1 << int(v) for v in np.nonzero(X[:, i])[0]), 'x')] for i in np.nonzero(b)[0]])
        key = (len(c['alpha']), a.max())
        if best is None or key < best[0]: best = (key, c)
if best:
    c = best[1]; print('verifier', verify(c)); json.dump(c, open(H+'/method/cert_row1_small.json', 'w')); g = {}
    for a, b, _ in c['cuts']: g[a] = g.get(a, 0)+b
    print('LEFT', c['alpha'], 'RIGHT', dict(sorted(g.items())), 'purifier', o)
print('DONE', time.strftime('%H:%M'))
