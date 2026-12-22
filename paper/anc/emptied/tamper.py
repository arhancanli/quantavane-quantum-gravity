"""Tamper test: altered copies of the certificates must be rejected by both verifiers. Kinds 1-9 destroy the statement or the format and must always be rejected.
Kind 10 moves one entry f_K(x) of an inner label by +-1. That can by chance give another correct map (a map is a proof whoever wrote it); so an accepted copy is counted only if
the full test of all pairs accepts it too, and MANIFEST.sha256 rejects every altered byte."""
import json, copy, random, sys, hashlib, os
import verify, verify2
R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); fac = json.load(open('facets7.json')); per = int(sys.argv[2]) if len(sys.argv) > 2 else 1; rej = {}; acc = {}; bad = 0
def party_label(c, p): return ''.join('1' if p in J else '0' for J, _ in c['positive'])
def alter(c, k):
    P = [p for p in 'ABCDEFGO' if p != c['case'][1]]; inner = [x for x in c['map'] if x not in {party_label(c, p) for p in P}]
    if k == 1: R.choice(c['negative'])[1] += 1
    if k == 2: r = R.choice(c['positive']); r[1] -= 1
    if k == 3: del c['map'][R.choice(inner)]
    if k == 4: x = party_label(c, R.choice(P)); y = c['map'][x]; j = R.randrange(len(y)); y[j] = c['negative'][j][1] - y[j]
    if k == 5: j = R.randrange(len(c['negative'])); c['map'][R.choice(inner)][j] = c['negative'][j][1] + 1
    if k == 6: j = R.randrange(len(c['negative'])); c['map'][R.choice(inner)][j] = 0.5
    if k == 7: r = R.choice(c['positive']); s = R.choice(c['negative']); r[0], s[0] = s[0], r[0]
    if k == 8: c['case'] = [(c['case'][0] + R.randrange(1, 7)) % 7, c['case'][1]]; same = verify.functional(fac[c['case'][0]], c['case'][1])[1] == verify.functional(fac[i], v)[1]; return not same
    if k == 9:                                                      # push one end of a tight flip away
        L = list(c['map']); R.shuffle(L)
        for x in L:
            for d in range(len(x)):
                y = x[:d] + ('0' if x[d] == '1' else '1') + x[d + 1:]
                if y in c['map'] and x in inner:
                    f, g = c['map'][x], c['map'][y]
                    if sum(abs(u - w) for u, w in zip(f, g)) == c['positive'][d][1]:
                        for j, (_, n) in enumerate(c['negative']):
                            if f[j] >= g[j] and f[j] < n: f[j] += 1; return True
                            if f[j] <= g[j] and f[j] > 0: f[j] -= 1; return True
        return False
    if k == 10: x = R.choice(inner); j = R.randrange(len(c['negative'])); n = c['negative'][j][1]; z = c['map'][x][j]; c['map'][x][j] = z + 1 if z == 0 or (z < n and R.random() < .5) else z - 1
    return True
for i in range(7):
    for v in 'CDEFGO':
        o = json.load(open('certs/%d%s.json' % (i, v)))
        for k in list(range(1, 10)) + [10] * per:
            c = copy.deepcopy(o)
            if not alter(c, k): continue
            r1 = verify.check(c, fac)[0]
            try: r2 = verify2.cert_ok(c, fac[c['case'][0]], c['case'][1]) == 'OK'
            except Exception: r2 = False
            if r1 != r2 or (r1 and (k < 10 or not verify.check(c, fac, True)[0])): bad += 1; print('PROBLEM', i, v, k, r1, r2)
            (acc if r1 else rej).__setitem__(k, (acc if r1 else rej).get(k, 0) + 1)
print('rejected by kind', rej, '| accepted (another correct map, confirmed on all pairs)', acc, '| problems', bad); sys.exit(bad > 0)
