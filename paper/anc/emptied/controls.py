"""Controls: the seven facets themselves minus their Bell part, at eight parties with the purifier. They are NOT valid, so no certificate may exist.
controls7.json gives for each an integer graph on which the functional is negative; every entropy is computed as a flow and matched with a cut of equal value."""
import json, sys, os
from collections import deque
PT = 'ABCDEFGO'; HOME = os.path.expanduser('~/quantavane-quantum-gravity')
def entropy(edges, term, R):                     # Edmonds-Karp in integers; returns the flow value after checking that a cut of the same value exists
    cap = {}
    for a, b, w in edges:
        for x, y in ((a, b), (b, a)): cap.setdefault(x, {}); cap[x][y] = cap[x].get(y, 0) + w
    orig = {x: dict(y) for x, y in cap.items()}; src = {term[p] for p in R}; dst = {term[p] for p in PT if p not in R}; fl = 0
    if src & dst: raise ValueError
    while True:
        par = {s: None for s in src}; Q = deque(src); hit = None
        while Q and hit is None:
            x = Q.popleft()
            for y, w in cap.get(x, {}).items():
                if w > 0 and y not in par:
                    par[y] = x
                    if y in dst: hit = y; break
                    Q.append(y)
        if hit is None: break
        path = []; y = hit
        while par[y] is not None: path.append((par[y], y)); y = par[y]
        d = min(cap[a][b] for a, b in path); fl += d
        for a, b in path: cap[a][b] -= d; cap[b][a] += d
    U = set(par); assert sum(w for x in U for y, w in orig.get(x, {}).items() if y not in U) == fl; return fl
def value(F, edges, term):                       # 2*(F - (Bell/2) I(A:B)) on the graph
    s = lambda R: entropy(edges, term, R); return 2 * sum(c * s(R) for R, c in F) - sum(c for R, c in F if ('A' in R) != ('B' in R)) * (s('A') + s('B') - s('AB'))
if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__)); fac = json.load(open(os.path.join(here, 'facets7.json'))); C = json.load(open(os.path.join(here, 'controls7.json'))); bad = 0
    for c in C:
        E = c['edges']; assert all(type(w) is int and w > 0 and a != b for a, b, w in E) and len(set(c['parties'].values())) == 8
        val = value(fac[c['facet']], E, c['parties']); bad += not (val == c['twice_value'] < 0)
        print('control facet', c['facet'], c['source'], '| vertices', len({x for e in E for x in e[:2]}), 'edges', len(E), 'max weight', max(e[2] for e in E), '| value of facet minus Bell part %d/2' % val, 'NOT VALID (exact)' if val < 0 else 'no witness')
    print('exact witnesses', len({c['facet'] for c in C}) - bad, 'of 7'); sys.exit(bad > 0 or {c['facet'] for c in C} != set(range(7)))
