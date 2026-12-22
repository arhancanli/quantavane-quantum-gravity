"""usage: python3 check_JC.py [graph_JC.json]     exit code 0 only if everything holds
The graph G_0 and inequality (14) of Ju and Czech, arXiv:2611.21726v1, as read by us.
Checked: the printed map is a contraction with the right values at the parties (so (14) is valid); value 2 on the Bell pair AB;
G_0 has I(A:B) = 2 and gives equality in (14); every entropy also by enumeration of all cuts; G_0 has exactly one minimum AB-cut K;
the graph I_K on K without A, B is connected with 9 vertices and 10 edges."""
import json, os, sys
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from mincut import entropies, mincut, bell_ab, index
J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, 'graph_JC.json'))); P = J['parties']
names = sorted({x for e in J['edges'] for x in e[:2]}); ids = {v: i for i, v in enumerate(names)}; n = len(names)
ed = [[ids[u], ids[v], w] for u, v, w in J['edges']]; term = [ids[p] for p in P]
L, R, f = J['left'], J['right'], J['contraction_map']; rb = [r for c, r in R for _ in range(c)]
bits = lambda p, regs: ''.join('1' if p in r else '0' for r in regs)
assert len(f) == 2**len(L) and all(len(k) == len(L) and len(v) == len(rb) and set(k+v) <= {'0', '1'} for k, v in f.items())
for p in P: assert f[bits(p, [r for _, r in L])] == bits(p, rb), 'boundary condition fails at '+p
for x in f:
    for y in f:
        assert sum(s != t for s, t in zip(f[x], f[y])) <= sum(c for (c, _), s, t in zip(L, x, y) if s != t), 'not a contraction'
S = entropies(n, ed, term); inner = [i for i in range(n) if i not in term]; best = [None]*128
for m in range(128):                                 # enumeration of all 2^11 cuts for each region
    side = {t: m >> k & 1 if k < 7 else 0 for k, t in enumerate(term)}
    for u in range(1 << len(inner)):
        for k, v in enumerate(inner): side[v] = u >> k & 1
        c = sum(w for a, b, w in ed if side[a] != side[b])
        if best[m] is None or c < best[m]: best[m] = c
assert best == S, 'flow and enumeration disagree'
val = lambda T, side: sum(c*T[index(r, P)] for c, r in side)
assert S[1]+S[2]-S[3] == 2 and val(S, L) == val(S, R) == J['both_sides'], 'no equality'
assert val(bell_ab(7), L) - val(bell_ab(7), R) == 2
v, small, large = mincut(n, ed, term[:2], term[2:]); assert small == large, 'minimum AB-cut not unique'
I = small - {ids['A'], ids['B']}; e = [(a, b) for a, b, w in ed if a in I and b in I]; comp = {min(I)}
while True:
    new = {x for p in e for x in p if comp & set(p)} - comp
    if not new: break
    comp |= new
assert comp == I and (len(I), len(e)) == (9, 10), 'I_K is not as stated'
print('(14) valid by the printed map; value on b_AB: 2; G_0: I(A:B) = 2, both sides', val(S, L), '; S(AB) =', v, '; K unique; I_K connected, 9 vertices, 10 edges'); print('ACCEPTED')
