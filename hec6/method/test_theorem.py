"""Exact tests of METHOD.md on random small graphs. (A) every vertex label lies in Lambda(S); (B) merged + subdivided graph has the same S;
(C) the verifier's label enumeration equals ntypes.cpp; label counts without saturation equal the published 4,12,81,2646. argv: seed, count."""
import sys, os, random, itertools, collections, time; H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0] = [H, os.path.join(H, 'method')]
os.chdir(H); import rt; from verify_cert import all_labels, terminals
def cuts(n, E, N, part=None):               # exact S and minimal minimum cuts by trying every cut; vertices 0..N terminals (N = purifier)
    k = n-N-1; F = (1 << N)-1; S = [0]*(F+1); W = [0]*(F+1)
    for J in range(1, F+1):
        best = None
        for a in range(1 << k):
            X = J | a << (N+1); c = sum(w for (u, v), w in E.items() if (X >> u ^ X >> v) & 1)
            if best is None or c < best: best, inter = c, X
            elif c == best: inter &= X
        S[J] = best; W[J] = inter
    return S, W
def subdivide(E, L):                        # E: {(label,label): w}; push every edge along a chain of labels of L
    out = collections.Counter(); todo = [(x, y, w) for (x, y), w in E.items()]
    while todo:
        x, y, w = todo.pop(); z = next((z for z in L if z != x and z != y and not (x ^ z) & (z ^ y)), None)
        if z is None: out[(min(x, y), max(x, y))] += w
        else: todo += [(x, z, w), (z, y, w)]
    return out
if __name__ == '__main__':
    from exact39 import maxflow
    for N, want in ((2, 4), (3, 12), (4, 81), (5, 2646)):
        F = (1 << N)-1; S = [0]+[10**6-(bin(m).count('1')-N/2)**2 for m in range(1, F+1)]; S = [int(100*s) for s in S]
        S = [0]+[S[m]+0 for m in range(1, F+1)]; print('N', N, 'labels without saturation', len(all_labels(S, N)), 'published', want, flush=True)
    rg = random.Random(int(sys.argv[1])); C = collections.Counter(); t = time.time()
    for it in range(int(sys.argv[2])):
        N = rg.choice((2, 3, 3, 4, 4, 5)); k = rg.randint(1, 5 if N < 5 else 4); n = N+1+k; p = rg.choice((.3, .5, .8)); hi = rg.choice((1, 2, 5))
        E = {(u, v): rg.randint(1, hi) for u in range(n) for v in range(u+1, n) if rg.random() < p and v > N}     # bulk edges and terminal-bulk edges
        for u in range(N+1):
            for v in range(u+1, N+1):
                if rg.random() < .15: E[(u, v)] = rg.randint(1, hi)
        S, W = cuts(n, E, N); lab = [sum(1 << J for J in range(1, 1 << N) if W[J] >> v & 1) for v in range(n)]
        L = all_labels(S, N); C['graphs'] += 1; C['labels allowed'] += all(x in set(L) for x in lab); C['terminal labels right'] += lab[:N+1] == terminals(N)
        st, T = rt.types(S, N, 10**5); C['enumerations agree'] += st == 'ok' and sorted(T) == L; C['has saturation'] += len(L) < {2: 4, 3: 12, 4: 81, 5: 2646}[N]
        M = collections.Counter()
        for (u, v), w in E.items():
            if lab[u] != lab[v]: M[(lab[u], lab[v])] += w
        G = subdivide(M, L); V = sorted(set(terminals(N)) | {x for e in G for x in e}); ix = {x: i for i, x in enumerate(V)}; tt = [ix[x] for x in terminals(N)]
        ed = [(ix[x], ix[y], w) for (x, y), w in G.items()]
        ok = all(maxflow(len(V), ed, [tt[i] for i in range(N) if J >> i & 1], [tt[i] for i in range(N+1) if i == N or not J >> i & 1]) == S[J] for J in range(1, 1 << N))
        ok2 = all(sum(w for (x, y), w in G.items() if (x ^ y) >> J & 1) == S[J] for J in range(1, 1 << N))
        C['same entropies after merging and subdividing'] += ok; C['label cuts cost S_J'] += ok2; C['subdivision changed the graph'] += G != M
    print(dict(C), round(time.time()-t), 's', flush=True); print('DONE', flush=True)
