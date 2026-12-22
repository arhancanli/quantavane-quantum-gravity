"""Second, independent verifier (standard library, integers; shares no code with verify.py). Everything is done with threshold cuts and bit masks.
For each case: labels = all m-bit masks that satisfy the nesting and disjointness conditions, found by testing all 2^m masks; the functional is evaluated from the definition
e''(S) = F(S with v emptied) - (Bell/2)(S_A+S_B-S_AB) on indicator vectors of single regions, not by collecting terms; the certificate is turned into cuts
U_{K,t} = {labels with f_K >= t}, t=1..b_K; each is tested to contain exactly the parties of K, and for ALL pairs of labels the number of cuts that separate them is
compared with the weighted distance (bits.count of XOR of cut membership masks).
Then a sanity test of the definitions: on random integer graphs the 42 functionals, evaluated from brute-force entropies, must be >= 0."""
import json, sys, os, random
PT = 'ABCDEFGO'
def region_key(s, v):                            # canonical 7-party region: bit mask over PT without v, complement taken if it holds B
    m = sum(1 << PT.index(p) for p in s if p != v); full = 255 & ~(1 << PT.index(v)); return full ^ m if m & 2 else m
def coefficient_vector(F, v):                    # evaluate e'' on delta vectors: S = 1 on one region class, 0 elsewhere
    out = {}; bell = sum(c for s, c in F if ('A' in s) != ('B' in s)); assert bell % 2 == 0
    terms = [(s, c) for s, c in F] + [('A', -bell // 2), ('B', -bell // 2), ('AB', bell // 2)]
    for r in range(256):
        if r & 2 or r >> PT.index(v) & 1 or not r: continue
        c = sum(c for s, c in terms if region_key(s, v) == r)
        if c: out[r] = c
    return out
def cert_ok(c, F, v):
    e = coefficient_vector(F, v); pos = [(region_key(s, v), n) for s, n in c['positive']]; neg = [(region_key(s, v), n) for s, n in c['negative']]
    if {**dict(pos), **{r: -n for r, n in neg}} != e or len(pos) + len(neg) != len(e) or min(n for _, n in pos + neg) <= 0: return 'coefficients'
    m = len(pos); need = []                      # forbidden pattern for a pair: (mask, value)
    for i in range(m):
        for j in range(m):
            R, Q = pos[i][0], pos[j][0]
            if i != j and R & Q == R: need.append((1 << i | 1 << j, 1 << i))
            if i < j and not R & Q: need.append((1 << i | 1 << j, 1 << i | 1 << j))
    lab = [x for x in range(1 << m) if not any(x & a == b for a, b in need)]; f = {sum(1 << i for i, z in enumerate(k) if z == '1'): y for k, y in c['map'].items() if len(k) == m}
    if sorted(f) != lab or len(c['map']) != len(lab): return 'labels'
    cuts = [(j, t) for j, (_, n) in enumerate(neg) for t in range(1, n + 1)]
    if any(len(y) != len(neg) or min(y) < 0 or any(u > n for u, (_, n) in zip(y, neg)) or any(type(u) is not int for u in y) for y in f.values()): return 'range'
    member = {x: sum(1 << i for i, (j, t) in enumerate(cuts) if f[x][j] >= t) for x in lab}
    for p in PT:
        if p != v:
            b = 1 << PT.index(p); x = sum(1 << i for i, (R, _) in enumerate(pos) if R & b)
            if member.get(x) != sum(1 << i for i, (j, t) in enumerate(cuts) if neg[j][0] & b): return 'party'
    lo = [sum(n for i, (_, n) in enumerate(pos[:9]) if z >> i & 1) for z in range(512)]; hi = [sum(n for i, (_, n) in enumerate(pos[9:]) if z >> i & 1) for z in range(1 << max(0, m - 9))]
    for k, x in enumerate(lab):
        mx = member[x]
        for y in lab[:k]:
            if bin(mx ^ member[y]).count('1') > lo[(x ^ y) & 511] + hi[(x ^ y) >> 9]: return 'pair'
    return 'OK'
def entropies(rng, v, bulk):                     # random graph on PT minus v plus bulk vertices; S[mask over PT] with v isolated
    n = 8 + bulk; w = {}; iv = PT.index(v)
    for i in range(n):
        for j in range(i):
            if i != iv and j != iv and i >= 8 and rng.random() < .55: w[i, j] = rng.randint(1, 4)
    S = [None] * 256
    for m in range(1 << n):
        c = sum(x for (i, j), x in w.items() if (m >> i ^ m >> j) & 1); k = m & 255
        if S[k] is None or c < S[k]: S[k] = c
    for k in range(256): assert S[k] == S[255 ^ k] == S[k ^ (1 << iv)]
    return S
if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__)); fac = json.load(open(os.path.join(here, 'facets7.json'))); n = 0; folder = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'certs')
    for i in range(7):
        for v in PT[2:]:
            c = json.load(open(os.path.join(folder, '%d%s.json' % (i, v)))); r = cert_ok(c, fac[i], v) if c['case'] == [i, v] else 'case'; n += r == 'OK'
            if r != 'OK': print(i, v, r)
    print('second verifier accepted %d of 42' % n); rng = random.Random(7); mn = [10 ** 9] * 42; zero = [0] * 42; tot = 0; bm = lambda s: sum(1 << PT.index(p) for p in s)
    for v_i, v in enumerate(PT[2:]):
        for _ in range(12):
            S = entropies(rng, v, 4); I = S[1] + S[2] - S[3]; tot += 1
            for i in range(7):
                b = sum(c for s, c in fac[i] if ('A' in s) != ('B' in s)); val = 2 * sum(c * S[bm(s)] for s, c in fac[i]) - b * I; k = 6 * i + v_i; mn[k] = min(mn[k], val); zero[k] += val == 0
    print('random graphs', tot, 'smallest value over all cases', min(mn), 'zeros', sum(zero)); sys.exit(n != 42 or min(mn) < 0)
