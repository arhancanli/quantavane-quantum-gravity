"""Infeasible LP -> exact integer certificate. certify(S,N): complete label list, inout for float duals, then exact repair (METHOD.md, Prop. E)."""
import sys, os, json, time; H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0] = [H, os.path.join(H, 'method')]
import numpy as np, highspy; import rt; from inout import inout
def exact(al, be, U, D, r, Q):              # round to integers over Q, then raise every alpha by the exact worst residual
    a = np.ceil(np.maximum(al, 0)*Q).astype(np.int64); b = np.floor(np.maximum(be, 0)*Q).astype(np.int64)
    res = U@b-D.T@a; rho = max(0, int(res.max())); a = a+rho; assert (U@b <= D.T@a).all()
    return a, b, rho
def certify(S, N, tlimit=300, limit=3000, nice=True, alln=None):
    t0 = time.time(); best = None                                                       # best purifier choice, remembering which one
    for o in range(N+1):
        W = S if o == N else rt.swap_purifier(S, N, o); st, T = rt.types(W, N, limit)
        if st == 'SSA': return dict(status='SSA')
        if st == 'ok' and (best is None or len(T) < len(best[2])): best = (o, W, T)
    if best is None: return dict(status='BIG')
    o, W, T = best; T = sorted(T); d = inout(W, N, T, tlimit=tlimit); info = dict(status=d['status'], types=len(T), lo=d['lo'], up=d['up'], purifier=o, sec=round(time.time()-t0, 1), sol=d)
    if d['status'] != 'not': return info
    q = (1 << N)-1; r = np.array(W[1:], dtype=np.int64); Ei = np.array([e[0] for e in d['E']]); Ej = np.array([e[1] for e in d['E']])
    B = np.array([[t >> j & 1 for j in range(1, q+1)] for t in T], dtype=np.int64); D = (B[Ei] != B[Ej]).astype(np.int64).T
    k = len(d['cuts']); du = d['dual']; al = np.maximum(-du[:q], 0); be = np.maximum(du[q:q+k], 0); J = np.array([a for a, _ in d['cuts']]); X = np.array([s for _, s in d['cuts']]).T; U = (X[Ei] != X[Ej]).astype(np.int64)
    eps = float(np.maximum(U@be-D.T@al, 0).max()); val = float(be@r[J]-al@r); info.update(edges=len(Ei), dual_value=val, dual_infeasibility=eps, bound=eps*float(r.sum()), sumS=int(r.sum()))
    cand = []
    for Q in (10**6, 10**7, 10**8):
        a, b, rho = exact(al, be, U, D, r, Q); v = int(b@r[J]-a@r)
        if v > 0: cand.append((a, b, f'rounded over {Q}, repair {rho}')); break
    if nice:                                                                            # small certificate: min sum(alpha) with violation 1, then look for a scaling to small integers
        h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1); inf = highspy.kHighsInf; m = len(Ei)
        for i in range(q): h.addVar(0, inf); h.changeColCost(i, 1.0)
        for i in range(k): h.addVar(0, inf)
        for e in range(m):
            c1 = np.nonzero(U[e])[0]; c2 = np.nonzero(D[:, e])[0]; h.addRow(-inf, 0, len(c1)+len(c2), np.r_[c2, q+c1].astype(np.int32), np.r_[-np.ones(len(c2)), np.ones(len(c1))])
        h.addRow(1, 1, q+k, np.arange(q+k, dtype=np.int32), np.r_[-r, r[J]].astype(float)); h.setOptionValue('time_limit', 60.0); h.run(); x = np.array(h.getSolution().col_value)
        if len(x) and h.getModelStatus() == highspy.HighsModelStatus.kOptimal:
            x[x < 1e-10] = 0; s = x[x > 0].min()
            for f in range(1, 1500):
                y = x*f/s; z = np.rint(y)
                if np.abs(y-z).max() < 2e-3:
                    a, b = z[:q].astype(np.int64), z[q:].astype(np.int64)
                    if (U@b <= D.T@a).all() and int(b@r[J]-a@r) > 0: cand.append((a, b, f'integer point, scale {f}')); break
    if not cand: info['cert'] = None; return info
    a, b, how = cand[-1]; g = int(np.gcd.reduce(np.r_[a, b])); a //= g; b //= g; keep = np.nonzero(b)[0]
    info['how'] = how; info['violation'] = f'{int(b@r[J])} > {int(a@r)}'
    info['cert'] = dict(N=N, target=[int(x) for x in S], purifier=o, labels=[format(t, 'x') for t in T], alpha={str(i+1): int(a[i]) for i in range(q) if a[i]},
                        cuts=[[int(J[c]+1), int(b[c]), format(sum(1 << int(v) for v in np.nonzero(X[:, c])[0]), 'x')] for c in keep])
    return info
def show(name, i): print(name, {k: (float('%.4g' % v) if isinstance(v, float) else v) for k, v in i.items() if k not in ('sol', 'cert')}, flush=True)
def side(c): 
    g = {}
    for J, b, _ in c['cuts']: g[J] = g.get(J, 0)+b
    return g
if __name__ == '__main__':
    from verify_cert import verify
    out = os.path.join(H, 'method')
    if sys.argv[1] == 'ghz': jobs = [('ghz4', [0]+[int((m & 7) != 0) for m in range(1, 64)], 6), ('ghz7', [0]+[1]*63, 6)]
    else:
        P = __import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'; i = int(sys.argv[2])
        S = [0]+list(map(int, open(P).read().split('\n')[1+i].split(','))); g = S[1]+S[2]-S[3]; jobs = [(f'row{i}_minus_bell', [2*x-g*y for x, y in zip(S, rt.bell(7, 0, 1))], 7)]
    for name, S, N in jobs:
        i = certify(S, N, tlimit=1500); show(name, i)
        if i.get('cert'):
            json.dump(i['cert'], open(f'{out}/cert_{name}.json', 'w')); t = time.time(); ok = verify(i['cert']); print('  verifier:', ok, round(time.time()-t, 1), 's', flush=True)
            if len(i['cert']['alpha']) < 40: print('  alpha', i['cert']['alpha'], ' gamma', side(i['cert']), flush=True)
    print('DONE', time.strftime('%H:%M'), flush=True)
