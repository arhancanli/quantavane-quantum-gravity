"""usage: python3 check_graphs.py [graph_Sstar.json [graphs_merged.json [graph_JC.json]]]     exit code 0 only if everything holds
1. graph_Sstar.json: the 49-vertex graph has the 127 entropies S*.
2. graphs_merged.json: for each of the 15 ways to identify two of C,D,E,F,G,O in the graph of graph_JC.json, the listed graph has
   exactly the entropies S - b_AB, where S (recomputed here) belongs to the identified graph and I(A:B) = 2."""
import json, os, sys, itertools
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from mincut import entropies, bell_ab
a = sys.argv[1:] + [None]*3; f = [a[i] or os.path.join(D, x) for i, x in enumerate(('graph_Sstar.json', 'graphs_merged.json', 'graph_JC.json'))]
g = json.load(open(f[0])); P = g['parties']; S = g['S']
assert P == 'ABCDEFGO' and len(S) == 128 and entropies(g['vertices'], g['edges'], [g['party_vertex'][p] for p in P]) == S, 'graph_Sstar: wrong entropies'
print('graph_Sstar: all 127 entropies agree;', g['vertices'], 'vertices,', len(g['edges']), 'edges; I(A:B) =', S[1]+S[2]-S[3])
assert S[1]+S[2]-S[3] == 2
J = json.load(open(f[2])); M = json.load(open(f[1]))['graphs']; sizes = []
assert sorted(M) == sorted(p+q for p, q in itertools.combinations('CDEFGO', 2)), 'graphs_merged: not the 15 pairs'
for pair, h in sorted(M.items()):
    p, q = pair; names = ['A', 'B'] + [x if x != p else pair for x in 'CDEFGO' if x != q]; assert h['parties'] == names
    ids = {v: i for i, v in enumerate(sorted({x for e in J['edges'] for x in e[:2]} - {q}))}; ids[q] = ids[p]
    s = entropies(len(ids) - 1, [[ids[u], ids[v], w] for u, v, w in J['edges']], [ids[x[0]] for x in names])
    assert s[1]+s[2]-s[3] == 2, pair
    want = [x-y for x, y in zip(s, bell_ab(6))]
    assert want == h['target'] and entropies(h['vertices'], h['edges'], [h['party_vertex'][x] for x in names]) == want, f'graphs_merged {pair}: wrong entropies'
    sizes.append(h['vertices'])
print('graphs_merged: 15 of 15 graphs have the entropies S - b_AB; vertices from', min(sizes), 'to', max(sizes)); print('ACCEPTED')
