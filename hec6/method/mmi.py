"""Theorem A', extra reduction from saturated MMI instances: for a partition A|B|C|D of all parties (purifier in D) with
S_AB+S_BC+S_AC = S_A+S_B+S_C+S_ABC, every label has x_ABC = x_AB or x_BC or x_AC, and every edge of positive weight is tight for the MMI map.
usage: mmi.py test seed count | mmi.py row1 | mmi.py stubborn"""
import sys, os, json, time, collections, random; H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0] = [H, os.path.join(H, 'method')]; os.chdir(H)
def sat_mmi(S, N):
    F = (1 << N)-1; out = []
    for A in range(1, F+1):
        R1 = F & ~A; B = R1
        while B:
            if B > A:
                R2 = R1 & ~B; C = R2
                while C:
                    if C > B and S[A | B]+S[B | C]+S[A | C] == S[A]+S[B]+S[C]+S[A | B | C]: out.append((A, B, C))
                    C = (C-1) & R2
            B = (B-1) & R1
    return out
def image(x, m):                              # contraction map of MMI on (AB,BC,AC) -> (A,B,C,ABC)
    A, B, C = m; p, q, r = x >> (A | B) & 1, x >> (B | C) & 1, x >> (A | C) & 1
    return (p, q, r), (p & r & (1-q), p & q & (1-r), q & r & (1-p), p | q | r)
def ok_label(x, M): return all((x >> (a | b | c) & 1) <= ((x >> (a | b) | x >> (b | c) | x >> (a | c)) & 1) for a, b, c in M)
def tight(x, y, M):
    for m in M:
        l, f = image(x, m); k, g = image(y, m); d = (l[0] ^ k[0])+(l[1] ^ k[1])+(l[2] ^ k[2])
        if d > 1 and d != sum(s != t for s, t in zip(f, g)): return False
        if d == 1 and f == g: return False
    return True
def reduce(W, N, T):
    import rt; M = sat_mmi(W, N); T2 = [x for x in T if ok_label(x, M)]; E = rt.reduced_edges(T2); return T2, [e for e in E if tight(T2[e[0]], T2[e[1]], M)], len(E), len(M)
if __name__ == '__main__':
    import rt
    if sys.argv[1] == 'test':
        from test_theorem import cuts; from verify_cert import terminals; rg = random.Random(int(sys.argv[2])); K = collections.Counter()
        for x in range(8):                    # the map itself: contraction on the cube
            for y in range(8):
                f = lambda x: image((x & 1) << 3 | (x >> 1 & 1) << 6 | (x >> 2 & 1) << 5, (1, 2, 4)); (l, a), (k, b) = f(x), f(y); assert sum(s != t for s, t in zip(a, b)) <= sum(s != t for s, t in zip(l, k))
        for _ in range(int(sys.argv[3])):
            N = rg.choice((3, 4, 4, 5)); n = N+1+rg.randint(1, 5 if N < 5 else 4); p = rg.choice((.3, .5, .8)); E = {(u, v): rg.randint(1, 2) for u in range(n) for v in range(max(u+1, N+1), n) if rg.random() < p}
            for u in range(N+1):
                for v in range(u+1, N+1):
                    if rg.random() < .15: E[(u, v)] = 1
            S, W = cuts(n, E, N); lab = [sum(1 << J for J in range(1, 1 << N) if W[J] >> v & 1) for v in range(n)]; M = sat_mmi(S, N)
            K['graphs'] += 1; K['with a saturated MMI'] += bool(M); K['labels obey the rule'] += all(ok_label(x, M) for x in lab); K['edges tight'] += all(lab[u] == lab[v] or tight(lab[u], lab[v], M) for u, v in E)
            st, T = rt.types(S, N, 3000)
            if st == 'ok' and len(T) < 400: T2, E2, e1, _ = reduce(S, N, T); K['labels before'] += len(T); K['labels after'] += len(T2); K['edges before'] += len(rt.reduced_edges(T)); K['edges after'] += len(E2)
        print(dict(K), flush=True)
    elif sys.argv[1] == 'row1':
        import inout; c = json.load(open('method/cert_row1_minus_bell.json')); from verify_cert import swapped; W = swapped(c['target'], 7, c['purifier']); T = [int(x, 16) for x in c['labels']]; t = time.time()
        T2, E2, e1, m = reduce(W, 7, T); print('row 1 minus Bell: saturated MMI', m, 'labels', len(T), '->', len(T2), 'edges', len(rt.reduced_edges(T)), '->', len(E2), round(time.time()-t, 1), 's', flush=True)
        rt.reduced_edges = lambda _: E2; d = inout.inout(W, 7, T2, tlimit=300); print('  solver', d['status'], 'lo', d['lo'], 'rounds', d['it'], round(d['sec'], 1), 's', flush=True)
    else:
        L = [b[3] for f in ('data/merge_unsettled_1000.json', 'data/merge_unsettled_2000.json') for b in json.load(open(f))]
        for U in L[:8]:
            st, W, T = rt.best_types(U, 6, 6000)
            if st == 'ok':
                M = sat_mmi(W, 6); print('six-party target: labels', len(T), 'saturated MMI', len(M), 'labels after', sum(ok_label(x, M) for x in T), flush=True)
    print('DONE', flush=True)
