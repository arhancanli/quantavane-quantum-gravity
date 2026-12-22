"""INTERNAL, not part of the release: writes the data files of paper/anc from the lane's own files. Run: python3 -I build_anc.py"""
import json, os, itertools
D = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'anc'); QG = os.path.dirname(os.path.dirname(D)); P = 'ABCDEFGO'
def dump(name, d, wide=()):                          # one line per top-level key, one line per item of the keys in `wide`
    out = []
    for k, v in d.items():
        if k in wide:
            it = [json.dumps(x) for x in v] if isinstance(v, list) else [json.dumps(a)+': '+json.dumps(b) for a, b in v.items()]
            o, c = '[]' if isinstance(v, list) else '{}'; out.append(json.dumps(k)+': '+o+'\n  '+',\n  '.join(it)+c)
        else: out.append(json.dumps(k)+': '+json.dumps(v))
    open(os.path.join(D, name), 'w').write('{\n'+',\n'.join(out)+'\n}\n'); json.load(open(os.path.join(D, name)))
L = lambda f: json.load(open(os.path.join(QG, f)))
IDX = 'entry number sum of 2^k over the parties in the region, k = place of the party in the list; the last party is the purifier; entry 0 is the empty region'
g = L('paper/checks/row_graph.json'); r = g['graph']; assert r['denominator'] == 1
dump('graph_Sstar.json', dict(about='graph that realises the vector S*; edges are [vertex, vertex, weight]', parties=P, order_of_S=IDX, S=g['S'], vertices=r['vertices'], party_vertex=dict(zip(P, r['party_vertices'])), edges=r['edges']))
M = L('paper/checks/merges15.json'); out = {}
for k, v in sorted(M.items()):
    r = v['graph']; assert r['denominator'] == 1 and v['I'] == 2; names = ['A', 'B']+[x if x != k[0] else k for x in 'CDEFGO' if x != k[1]]
    out[k] = dict(parties=names, target=v['target'], vertices=r['vertices'], party_vertex=dict(zip(names, r['party_vertices'])), edges=r['edges'])
dump('graphs_merged.json', dict(about='key XY: the parties X and Y of the graph in graph_JC.json are identified; target = S - b_AB; the graph realises target', order_of_target=IDX, graphs=out), ('graphs',))
src = open(os.path.join(QG, 'hec6/bellx.py')).read(); i = src.index('G7='); G7 = eval(src[i+3:src.index("if __name__", i)])
s = open(os.path.join(QG, 'paper/checks/paper_checks.py')).read(); rows = s.split("rows='''")[1].split("'''")[0].split()
dump('graph_JC.json', dict(about='graph of Figure 1 and inequality (14) of arXiv:2611.21726v1 as read by us; left >= right; each side is a list of [coefficient, region]; the map sends a bit string over the left regions to one over the right regions, each repeated as often as its coefficient', parties=P, edges=[list(e) for e in G7[1]],
     left=[[5, 'ACDE'], [4, 'BCDF'], [4, 'BCEG'], [5, 'ACFG']], right=[[4, 'B'], [2, 'ADE'], [3, 'ACEF'], [2, 'BCDEF'], [1, 'ACDG'], [2, 'AFG'], [2, 'BCEFG']], both_sides=152, contraction_map=dict(zip(rows[::2], rows[1::2]))), ('contraction_map',))
for f, n, ch in (('hec6/lane4/cert_4_333_0.json', 'four', [5, 5, 8, 108]), ('hec6/lane4/cert_3_355_0.json', 'three', [6, 6, 10, 198])):
    d = L(f); J = [j for j, w in enumerate(d['w']) if w]; assert all(d['w'][j] == 1 for j in J); lab = [d['labels'][j] for j in J]; sg = [d['sigma'][j] for j in J]; t = range(len(J)); m, k = d['m'], d['N']
    dump(f'example_{n}.json', {'about': 'coefficients z_i of S(A X_i), d_q of S(q), -b_k of S(A Z_k); labels[q] = number of the cube vertex x_q, p[k][x] = value of p_k at the vertex x; the graph has the cube edges [x, y, weight] and an edge of weight 1 from each party q to x_q, A at the vertex 2^m-1, B at 0',
        'm': m, 'n': k, 'z': d['z'], 'b': d['b'], 'd': [sum(d['b'][i]-d['p'][i][lab[j]] if sg[j][i] else d['p'][i][lab[j]] for i in range(k)) for j in t], 'X': [[j for j in t if lab[j] >> i & 1] for i in range(m)], 'Z': [[j for j in t if sg[j][i]] for i in range(k)],
        'labels': lab, 'p': d['p'], 'cube_edges': d['edges'], 'S_A,S_B,S_AB,both_sides': ch}, ('p',))
C = L('hec6/method/cert_row1_minus_bell.json'); o = C['purifier']; assert o == 1; nm = lambda J: ''.join(sorted('O' if b == o else P[b] for b in range(7) if J >> b & 1))
lab = [int(x, 16) for x in C['labels']]; F = range(1, 128)
def minimal(x): on = [J for J in F if x >> J & 1]; return [nm(J) for J in on if not any(K != J and K & J == K for K in on)]
dump('certificate_Sstar.json', dict(about='S* - b_AB is not realisable; B is the purifier o; regions are strings of the other parties; label = list of its minimal regions; cuts: J = region, b = coefficient, U = numbers of the labels in the set (counted from 0)', o='B', order_of_S=IDX.replace('the last party', 'here O'), S=g['S'],
     a={nm(int(J)): v for J, v in C['alpha'].items() if v}, labels=[minimal(x) for x in lab], cuts=[dict(J=nm(J), b=b, U=[i for i in range(len(lab)) if int(U, 16) >> i & 1]) for J, b, U in C['cuts']]), ('labels', 'cuts'))
f5 = L('hec6/data/facets_n5.json'); order = [''.join(c) for k in range(1, 6) for c in itertools.combinations('ABCDE', k)]
dump('facets_five_parties.json', dict(about='sum of coefficient * S(region) >= 0; one representative of each class', facets=[{R: c for R, c in zip(order, f) if c} for f in f5]), ('facets',))
print('written', sorted(x for x in os.listdir(D) if x.endswith('.json')))
