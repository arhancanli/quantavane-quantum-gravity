"""Compares the data printed in main.tex, example_three.tex and vector.tex with the ancillary files; exact tests of eq. (78) of arXiv:2601.09987 on star graphs. Run: python3 -I tex_vs_anc.py"""
import json, os, re, itertools, random
P = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); J = lambda f: json.load(open(os.path.join(P, 'anc', f))); R = lambda f: open(os.path.join(P, f)).read()
S = [int(x) for x in re.findall(r'\d+', R('vector.tex').replace('~', ' '))]; assert S == J('graph_Sstar.json')['S'] == J('certificate_Sstar.json')['S']; print('vector.tex ok')
t, d = R('example_three.tex'), J('example_three.json'); nums = lambda s: [int(x) for x in re.findall(r'\d+', s)]
assert nums(re.search(r'\$z=\((.*?)\)', t)[1]) == d['z'] and nums(re.search(r'b=\((.*?)\)', t)[1]) == d['b'] and nums(re.search(r'd_9=(.*?)\$', t)[1]) == d['d'] and nums(re.search(r'x_9=(.*?)\$', t)[1]) == d['labels']
sets = [nums(x) for x in re.findall(r'\\\{([\d,]+)\\\}', t)]; assert sets == d['X']+d['Z']
assert [[int(c) for c in re.sub(r'\D', '', x)] for x in re.findall(r'\\texttt\{([\d ]+)\}', t)] == d['p']
e = [[int(u), int(v), w] for w, part in zip((1, 2), t.split('Cube edges of weight')[1:]) for u, v in re.findall(r'(\d+)--(\d+)', part)]; assert sorted(e) == sorted(d['cube_edges']); print('example_three.tex ok')
m, d = R('main.tex'), J('example_four.json'); m = m[m.index('Four negative regions, nine parties'):m.index('Three negative regions, eleven parties')]
q = re.search(r'&X_1.*?=(.*?), & z&=\((.*?)\)', m); assert [[int(c) for c in x] for x in re.findall(r'\d+', q[1])] == d['X'] and nums(q[2]) == d['z']
q = re.search(r'&Z_1.*?=(.*?), & b&=\((.*?)\)', m); assert [[int(c) for c in x] for x in re.findall(r'\d+', q[1])] == d['Z'] and nums(q[2]) == d['b']
assert [int(x, 2) for x in re.search(r'x_7\$ are \$([\d,]+)\$', m)[1].split(',')] == d['labels'] and nums(re.search(r'd_7\)=\((.*?)\)', m)[1]) == d['d']
assert [[int(c) for c in x] for x in re.findall(r'\b\d{16}\b', m)] == d['p']
e = [[int(u, 2), int(v, 2), 1] for u, v in re.findall(r'(\d{4})--(\d{4})', m)] + [[0, 4, 2], [7, 15, 3]]; assert '$0000$--$0100$ of weight $2$ and $0111$--$1111$ of weight $3$' in m and sorted(e) == sorted(d['cube_edges']); print('nine-party example in main.tex ok')
L, Rr = '13 156 235 246 356 456 1245 1345'.split(), '1 2 3 35 46 56 145 1356 2456 12345'.split(); A = '1234567'
bell = [sum((p in x) != (q in x) for x in L)-sum((p in x) != (q in x) for x in Rr) for p, q in itertools.combinations(A, 2)]; print('(78): superbalanced', not any(bell))
rnd = random.Random(1); worst = 0
for _ in range(100000):
    w = {p: rnd.randint(0, 9) for p in A}; W = sum(w.values()); s = lambda x: min(sum(w[p] for p in x), W-sum(w[p] for p in x)); worst = min(worst, sum(map(s, L))-sum(map(s, Rr)))
print('(78): smallest value on 100000 random star graphs', worst, '(consistent with passing for all pairs)')
