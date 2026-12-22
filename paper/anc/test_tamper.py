"""usage: python3 test_tamper.py     Each checker must accept the file as it is and reject every changed copy. Exit code 0 only if that is so."""
import copy, json, os, subprocess, sys, tempfile
D = os.path.dirname(os.path.abspath(__file__)); load = lambda f: json.load(open(os.path.join(D, f)))
def run(prog, files): return subprocess.run([sys.executable, '-I', os.path.join(D, prog)]+files, capture_output=True, text=True).returncode == 0
def edited(path, fn):                                # path: keys down to the entry that fn changes
    def g(d):
        for k in path[:-1]: d = d[k]
        d[path[-1]] = fn(d[path[-1]])
    return g
inc = lambda x: x+1; dec = lambda x: x-1; half = lambda x: x//2; flip = lambda s: ('1' if s[0] == '0' else '0')+s[1:]
def without(key, i):
    def g(d): del d[key][i]
    return g
gS, gM, C = load('graph_Sstar.json'), load('graphs_merged.json'), load('certificate_Sstar.json'); big = max(C['a'], key=C['a'].get)
tests = [
 ('check_graphs.py', ['graph_Sstar.json'], 0, [('S entry', edited(['S', 77], inc)), ('party moved', edited(['party_vertex', 'C'], inc))] + [(f'edge {i} lowered', edited(['edges', i, 2], dec)) for i in range(len(gS['edges']))]),
 ('check_graphs.py', ['graph_Sstar.json', 'graphs_merged.json'], 1, [(f'{k} edge at A lowered', edited(['graphs', k, 'edges', 0, 2], dec)) for k in gM['graphs']] + [('target entry', edited(['graphs', 'EF', 'target', 20], dec))]),
 ('check_JC.py', ['graph_JC.json'], 0, [('map bit', edited(['contraction_map', '0110'], flip)), ('edge weight', edited(['edges', 0, 2], inc)), ('coefficient', edited(['left', 1, 0], dec))]),
 ('check_examples.py', ['example_four.json'], 0, [('z', edited(['z', 0], dec)), ('p', edited(['p', 1, 5], inc)), ('d', edited(['d', 2], inc)), ('graph edge', edited(['cube_edges', 0, 2], inc)), ('Z', edited(['Z', 0, 0], inc))]),
 ('check_examples.py', ['example_four.json', 'example_three.json'], 1, [('b', edited(['b', 0], inc)), ('p', edited(['p', 2, 40], inc)), ('d', edited(['d', 2], dec)), ('graph edge', edited(['cube_edges', 0, 2], dec))]),
 ('check_certificate.py', ['certificate_Sstar.json'], 0, [('label removed', without('labels', 60)), ('largest a halved', edited(['a', big], half)), ('b too large', edited(['cuts', 7, 'b'], lambda x: x+10**7)), ('one cut removed', without('cuts', 0)),
     ('party on the wrong side', edited(['cuts', 3, 'U'], lambda U: [u for u in U if u] if 0 in U else U+[0])), ('S entry', edited(['S', 77], inc))]),
 ('check_facets5.py', ['facets_five_parties.json'], 0, [('coefficient', lambda d: d['facets'][-1].update({next(iter(d['facets'][-1])): 9})), ('one facet removed', without('facets', 2))])]
ok = True
with tempfile.TemporaryDirectory() as t:
    for prog, files, which, muts in tests:
        full = [os.path.join(D, f) for f in files]; good = run(prog, full); bad = []; tmp = os.path.join(t, 'changed.json')
        for name, fn in muts:
            d = copy.deepcopy(load(files[which])); fn(d); json.dump(d, open(tmp, 'w'))
            if run(prog, [tmp if i == which else f for i, f in enumerate(full)]): bad.append(name)
        ok &= good and not bad; print(prog, files[which], ': original', 'accepted' if good else 'REJECTED', ';', len(muts)-len(bad), 'of', len(muts), 'changed copies rejected', bad or '', flush=True)
print('PASSED' if ok else 'NOT PASSED'); sys.exit(0 if ok else 1)
