"""The decision method against the completely known cones N=4 (SA+MMI) and N=5 (8 facet classes). Truth = facets, exact integers.
Yes answers: exact integer graph against the ORIGINAL target. No answers: exact certificate, passed by verify_cert. argv: N seed count maxlabels."""
import sys, os, random, itertools, collections, json, time; H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0] = [H, os.path.join(H, 'method')]
os.chdir(H); import numpy as np; import rt; from make_cert import certify; from verify_cert import verify, swapped, terminals; from test_theorem import cuts; from exact39 import maxflow; from colgen2 import colgen2
def facets(N):
    F = (1 << N)-1; sub = [sum(1 << i for i in c) for k in range(1, N+1) for c in itertools.combinations(range(N), k)]
    if N == 5: base = json.load(open(H+'/data/facets_n5.json'))
    else:
        def row(d): return [d.get(m, 0) for m in sub]
        base = [row({1: 1, 2: 1, 3: -1}), row({3: 1, 5: 1, 6: 1, 1: -1, 2: -1, 4: -1, 7: -1}), row({3: 1, 5: 1, 9: 0, 6: 1, 1: -1, 2: -1, 4: -1, 7: -1}),
                row({3: 1, 5: 1, 1: -1, 6: 1, 7: -1, 2: -1, 4: -1}), row({3: 1, 13: 1, 14: 1, 1: -1, 2: -1, 12: -1, 15: -1}), row({3: 1, 1: 1, 2: -1})]
    out = set(); full = 2*F+1
    for b in base:
        for p in itertools.permutations(range(N+1)):
            v = [0]*(F+1)
            for m, c in zip(sub, b):
                if c: X = sum(1 << p[i] for i in range(N) if m >> i & 1); X = full ^ X if X >> N & 1 else X; v[X] += c
            out.add(tuple(v))
    return np.array(sorted(out), dtype=np.int64)
def exact_yes(S, N, o, sol):                # rational rounding, then integer max-flows on the relabelled target computed by the verifier's own swap
    W = swapped(S, N, o); w = np.asarray(sol['w']); T = sol['T']; tid = [T.index(t) for t in terminals(N)]
    for D in range(1, 121):
        z = np.rint(w*D).astype(np.int64)
        if np.abs(w*D-z).max() > 5e-3: continue
        ed = [(sol['E'][i][0], sol['E'][i][1], int(z[i])) for i in np.nonzero(z)[0]]
        if all(maxflow(len(T), ed, [tid[i] for i in range(N) if m >> i & 1], [tid[i] for i in range(N+1) if i == N or not m >> i & 1]) == D*W[m] for m in range(1, 1 << N)): return True
    return False
def frame(S, N, W): return next(o for o in range(N, -1, -1) if swapped(S, N, o) == list(W))
if __name__ == '__main__':
    N, seed, cnt, lim = map(int, sys.argv[1:5]); FA = facets(N); print('facets', len(FA), flush=True); rg = random.Random(seed); C = collections.Counter(); seen = set(); t = time.time(); worst = 9
    def rand(k):
        n = N+1+k; E = {(u, v): rg.randint(1, 2) for u in range(n) for v in range(max(u+1, N+1), n) if rg.random() < .6}
        for u in range(N+1):
            for v in range(u+1, N+1):
                if rg.random() < .12: E[(u, v)] = 1
        return np.array(cuts(n, E, N)[0])
    import highspy
    def ghz():                               # GHZ state on a random set of at least four parties: SSA holds, monogamy fails
        P = rg.sample(range(N+1), rg.randint(4, N+1)); M = sum(1 << p for p in P); M2 = M if not M >> N & 1 else None
        return np.array([0]+[int(0 < bin(m & M).count('1') < len(P)) for m in range(1, 1 << N)])
    MM = [f for f in FA if abs(f).sum() <= 7] if N == 5 else []; HARD = [f for f in FA if abs(f).sum() > 7] if N == 5 else []
    def hard():                              # vertex of {SA, MMI, sum S = 1} minimising a random genuinely five-party facet: obeys SA, SSA, MMI, violates it
        f = rg.choice(HARD); h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1); F = (1 << N)-1
        for m in range(F): h.addVar(0, highspy.kHighsInf); h.changeColCost(m, float(f[m+1])+rg.random()*.02)
        for g in MM: c = np.nonzero(g[1:])[0]; h.addRow(0, highspy.kHighsInf, len(c), c.astype(np.int32), g[1:][c].astype(float))
        h.addRow(1, 1, F, np.arange(F, dtype=np.int32), np.ones(F)); h.run(); x = np.array(h.getSolution().col_value); s = x[x > 1e-9].min()
        for k in range(1, 200):
            if np.abs(x*k/s-np.rint(x*k/s)).max() < 1e-6: return np.array([0]+[int(v) for v in np.rint(x*k/s)])
        return None
    while C['tested'] < cnt and time.time()-t < 1500:
        S = 2*rand(rg.randint(1, 3))-rg.choice((1, 1, 2))*rand(rg.randint(0, 1))
        if rg.random() < .3: S = S+2*rand(2)
        kind = rg.choice(('graph', 'ghz', 'hard') if N == 5 else ('graph', 'ghz', 'ghz'))
        if kind == 'ghz': S = rg.randint(1, 3)*rand(rg.randint(1, 2))+rg.randint(1, 2)*ghz()
        if kind == 'hard':
            x = hard()
            if x is None: continue
            S = 2*x+rg.randint(0, 2)*rand(1)
        S[0] = 0
        if (S[1:] <= 0).any(): C['skipped: not positive'] += 1; continue
        S = [int(x) for x in S]; k = tuple(S)
        if k in seen: continue
        seen.add(k); truth = bool((FA@np.array(S) >= 0).all()); i = certify(S, N, tlimit=40, limit=lim, nice=False)
        if i['status'] in ('SSA', 'BIG', 'timeout'):
            C['skipped: '+i['status']] += 1; C['SSA skipped but in the cone (must be 0)'] += i['status'] == 'SSA' and truth; continue
        C['tested'] += 1; C['outside, SA+MMI hold'] += bool(kind == 'hard' and not truth); C['in cone' if truth else 'outside'] += 1; yes = i['status'] == 'realisable'; C['WRONG inout'] += yes != truth
        if yes: C['exact graph'] += exact_yes(S, N, i['purifier'], i['sol'])
        else:
            C['exact certificate, verified'] += bool(i['cert']) and verify(i['cert'])[0]; worst = min(worst, i['lo']/max(i['bound'], 1e-15))
            C['no-certificate cases'] += not i['cert']
        d = colgen2(S, N, tlimit=6, seed=seed); C['colgen2 '+d['status']] += 1; C['WRONG colgen2'] += (d['status'] == 'realisable') != truth if d['status'] in ('realisable', 'not') else 0
        if d['status'] == 'realisable': C['colgen2 exact graph'] += exact_yes(S, N, frame(S, N, d['sol']['S']), d['sol'])
        if C["tested"] % 20 == 0: print(dict(C), round(time.time()-t), flush=True)
    print('N', N, dict(C), 'smallest lo/bound', '%.3g' % worst, round(time.time()-t), 's', flush=True); print('DONE', flush=True)
