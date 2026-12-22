# Referee program for QG3_LANE1 (22 Dec 2026). Written from the statements only; exact integers throughout.
# Parties 0..n-1 (purifier included). A bipartition is a bitmask; key = the side that does not contain party n-1.
import random, itertools, sys
rnd = random.Random(20261222)
def key(J, n):
    F = (1 << n) - 1
    return J if not J >> (n-1) & 1 else F ^ J
def keys(n): return range(1, 1 << (n-1))
def wt(J, w): return sum(w[k] for k in range(len(w)) if J >> k & 1)
def star(w):                       # min over the two positions of the inner vertex
    n = len(w); F = (1 << n) - 1
    return {J: min(wt(J, w), wt(F ^ J, w)) for J in keys(n)}
def ent(S, J, n):
    J = key(J, n); return S[J] if J else 0
def MI(S, i, j, n): return ent(S, 1<<i, n) + ent(S, 1<<j, n) - ent(S, 1<<i | 1<<j, n)
def sep(J, i, j): return (J >> i & 1) != (J >> j & 1)
def b(Q, i, j): return sum(q for J, q in Q.items() if sep(J, i, j))
def ev(Q, S): return sum(q * S[J] for J, q in Q.items())
def add(Q, J, v, n):
    J = key(J, n)
    if J: Q[J] = Q.get(J, 0) + v
def qcoef(Q, c, o, n):             # q_T for J = cT | rest, o in the rest
    F = (1 << n) - 1; out = {}
    for J, v in Q.items():
        if sep(J, c, o):
            K = J if J >> c & 1 else F ^ J
            out[K ^ (1 << c)] = out.get(K ^ (1 << c), 0) + v
    return out
def pcoef(Q, c, o, n):
    F = (1 << n) - 1; out = {}
    for J, v in Q.items():
        if not sep(J, c, o):
            K = J if not J >> c & 1 else F ^ J
            out[K] = out.get(K, 0) + v
    return out
cnt = {}
def ok(name, cond):
    a = cnt.setdefault(name, [0, 0]); a[0] += 1; a[1] += (not cond)
pos = lambda t: t if t > 0 else 0

# ---- identities (1) and Lemma 1, for each unit vector Q = S(J) (the statement is linear in Q, so this covers all real Q)
def lemma1(n, c, o, y, s, tag, wrong=False):
    Y = sum(y); w = [0]*n; oth = [k for k in range(n) if k not in (c, o)]
    for k, v in zip(oth, y): w[k] = v
    ybase = w[:]; w[c] = Y - s; w[o] = s; S = star(w)
    for J in keys(n):
        Q = {J: 1}; q = qcoef(Q, c, o, n); p = pcoef(Q, c, o, n); bco = b(Q, c, o)
        t1 = tag.replace('CONTROL ', '')   # identities (1) are not altered in the control, only (2) is
        ok(t1+' (1) sum q', sum(q.values()) == bco)
        for i in oth:
            r = sum(v for T, v in q.items() if T >> i & 1); m = sum(v for T, v in p.items() if T >> i & 1)
            ok(t1+' (1) r+m, b-r+m', r + m == b(Q, o, i) and bco - r + m == b(Q, c, i))
        g = (lambda i: b(Q, c, i)) if wrong else (lambda i: b(Q, o, i))
        rhs = bco*(Y-s) + sum(g(i)*ybase[i] for i in oth) - 2*sum(v*pos(wt(T, ybase)-s) for T, v in q.items())
        ok(tag+' (2)', ev(Q, S) == rhs)
for n in (3, 4, 5):
    for y in itertools.product(range(0, 4), repeat=n-2):
        for s in range(sum(y)+1):
            for c, o in ((0, 1), (n-1, 0), (1, n-1)): lemma1(n, c, o, y, s, 'L1 exhaustive')
for _ in range(150):
    n = rnd.choice((6, 7, 8)); c, o = rnd.sample(range(n), 2); y = [rnd.choice((0, rnd.randint(1, 60))) for _ in range(n-2)]; Y = sum(y)
    lemma1(n, c, o, y, rnd.choice((0, Y, min(1, Y), max(Y-1, 0), rnd.randint(0, Y))), 'L1 random n=6-8')
for _ in range(40): lemma1(5, 0, 1, [rnd.randint(1, 9) for _ in range(3)], rnd.randint(0, 3), 'CONTROL L1 with b_ci', wrong=True)

# ---- Lemma 2: S - sum (I/2) Bell is a star vector with every I = 0. Doubled weights keep integers.
hist = {'max simultaneous pairs': 0, 'oversize leg': 0, 'triangle': 0, '>=2 pairs': 0}
def lemma2(w, tag, coef=1, S=None):
    n = len(w); S = star([2*x for x in w]) if S is None else S
    I = {(i, j): MI(S, i, j, n) for i, j in itertools.combinations(range(n), 2)}
    k = sum(v > 0 for v in I.values()); hist['max simultaneous pairs'] = max(hist['max simultaneous pairs'], k)
    hist['>=2 pairs'] += k >= 2; hist['oversize leg'] += 2*max(w) > sum(w)
    hist['triangle'] += any(I[a] > 0 and I[b_] > 0 and I[c_] > 0 for a, b_, c_ in (((i, j), (i, k2), (j, k2)) for i, j, k2 in itertools.combinations(range(n), 3)))
    R = {J: 2*S[J] - coef*sum(v for (i, j), v in I.items() if sep(J, i, j)) for J in S}   # doubled residual
    legs = [ent(R, 1 << i, n) for i in range(n)]
    good = min(legs) >= 0 and R == star(legs) and all(MI(R, i, j, n) == 0 for i, j in I) and all(v % 2 == 0 for v in I.values())
    ok(tag, good); return R
for n in (2, 3, 4, 5):
    for w in itertools.combinations_with_replacement(range(0, 7), n): lemma2(list(w), 'L2 exhaustive n<=5')
for _ in range(1500):
    n = rnd.randint(4, 7); w = [rnd.randint(0, 40) for _ in range(n)]
    if rnd.random() < .5: w[rnd.randrange(n)] += rnd.randint(20, 90)
    if rnd.random() < .3: w[rnd.randrange(n)] += rnd.randint(20, 90)
    lemma2(w, 'L2 random n=4-7')
for _ in range(100): lemma2([rnd.randint(8, 20), rnd.randint(8, 20), rnd.randint(1, 5), rnd.randint(1, 5)], 'CONTROL L2 coefficient I not I/2', coef=2)
def tree(l, r, e):                 # non-star: two inner vertices joined by an edge e
    n = len(l)+len(r); w = l+r; S = {}
    for J in keys(n):
        A = wt(J, l+[0]*len(r)); B = wt(J, [0]*len(l)+r)
        S[J] = min(A, sum(l)-A, 10**9) if False else min(x+z+(e if sx != sz else 0) for sx, x in ((0, A), (1, sum(l)-A)) for sz, z in ((0, B), (1, sum(r)-B)))
    return S
for _ in range(100):
    e = 2*rnd.randint(1, 3); lemma2([1]*6, 'CONTROL L2 on two-vertex trees', S=tree([2*rnd.randint(2, 4) for _ in range(3)], [2*rnd.randint(2, 4) for _ in range(3)], e))

# ---- Theorem 2 as an exact identity Q'(S) = Q(S*) for arbitrary integer Q, and b(Q') = 0
def prime(Q, n):                   # 2 Q'
    P = {J: 2*v for J, v in Q.items()}
    for i, j in itertools.combinations(range(n), 2):
        x = b(Q, i, j); add(P, 1 << i, -x, n); add(P, 1 << j, -x, n); add(P, 1 << i | 1 << j, x, n)
    return P
for _ in range(400):
    n = rnd.randint(4, 6); Q = {J: rnd.randint(-5, 5) for J in keys(n)}; P = prime(Q, n)
    ok("T2 b(Q')=0", all(b(P, i, j) == 0 for i, j in itertools.combinations(range(n), 2)))
    w = [rnd.randint(0, 20) for _ in range(n)]
    if rnd.random() < .5: w[0] += 40
    R = lemma2(w, 'L2 inside T2'); ok("T2 Q'(S)=Q(S*)", ev(P, star([2*x for x in w])) == ev(Q, R))   # 2Q' on 2w ; Q on doubled residual of 2w

# ---- Theorem 1: direct test with concave integer sequences against star values, both directions, superbalanced Q
def concave(M):                    # random concave integer function on 0..M
    sl = sorted((rnd.randint(-30, 30) for _ in range(rnd.randint(1, 4))), reverse=True); cuts = sorted(rnd.randint(0, M) for _ in sl[1:]); h = [rnd.randint(-9, 9)]
    for t in range(M): h.append(h[-1] + sl[sum(t >= x for x in cuts)])
    return h
neg_star = neg_h = 0
def thm1(Q, n, c, o, y, tag, expect_valid):
    global neg_star, neg_h
    oth = [k for k in range(n) if k not in (c, o)]; yb = [0]*n
    for k, v in zip(oth, y): yb[k] = v
    Y = sum(y); q = qcoef(Q, c, o, n); vals = []
    for s in range(Y+1):
        w = yb[:]; w[c] = Y-s; w[o] = s; vals.append(ev(Q, star(w)))
    good = min(vals) >= 0
    # every concave function on {0..Y}: extreme rays computed directly = the functions min(t, s) up to affine parts, plus random ones
    dual = all(sum(v*min(wt(T, yb), s) for T, v in q.items()) >= 0 for s in range(Y+1))
    rand = all(sum(v*h[wt(T, yb)] for T, v in q.items()) >= 0 for h in (concave(Y) for _ in range(12)))
    neg_star += not good; neg_h += not rand
    ok(tag+' stars<=>concave', good == dual); ok(tag+' stars ok => random concave ok', (not good) or rand)
    if expect_valid: ok(tag+' passes', good and dual and rand)
    return good and dual and rand
for _ in range(500):
    n = rnd.choice((4, 5, 6)); Q = prime({J: rnd.randint(-3, 3) for J in keys(n)}, n); c, o = rnd.sample(range(n), 2)
    thm1(Q, n, c, o, [rnd.randint(0, 6) for _ in range(n-2)], 'T1 random superbalanced Q', False)
print('random superbalanced Q: star-negative', neg_star, ' random-concave-negative', neg_h, 'of 500')
def parse(txt, n):
    Q = {}
    for tok in txt.split(): add(Q, sum(1 << 'ABCDEF'.index(ch) for ch in tok[1:]), 1 if tok[0] == '+' else -1, n)
    return Q
known = {'MMI': ('+AB +BC +AC -A -B -C -ABC', 4),
 'cyclic5': ('+ABC +BCD +CDE +DEA +EAB -AB -BC -CD -DE -EA -ABCDE', 6),
 'GHH Q5': ('+ABC +ABD +ACE +BCD +BCE -A -BC -BD -CE -ABCD -ABCE', 6),
 'GHH Q7': ('+AD +BC +ABE +ACE +ADE +BDE +CDE -ABDE -ACDE -BCE -AE -DE -A -B -C -D', 6)}
for nm, (t, n) in known.items():
    Q = parse(t, n); ok('known Q superbalanced', all(b(Q, i, j) == 0 for i, j in itertools.combinations(range(n), 2)))
    for c, o in itertools.permutations(range(n), 2):
        for _ in range(4): thm1(Q, n, c, o, [rnd.randint(0, 7) for _ in range(n-2)], 'T1 known '+nm, True)
    M = {J: -v for J, v in Q.items()}; bad = 0
    for c, o in itertools.combinations(range(n), 2):
        for _ in range(4): bad += not thm1(M, n, c, o, [rnd.randint(1, 7) for _ in range(n-2)], 'T1 minus known', False)
    ok('CONTROL -%s passes everywhere' % nm, bad == 0)
# Control: drop the hypothesis b = 0. Q = I(B:c)+I(B:o), fourth party D: valid, yet the majorisation sum is negative.
Q = {}
for x in (0, 1): add(Q, 1 << 2, 1, 4); add(Q, 1 << x, 1, 4); add(Q, 1 << 2 | 1 << x, -1, 4)
q = qcoef(Q, 0, 1, 4); yb = [0, 0, 2, 3]
ok('CONTROL T1 without b=0', sum(v*min(wt(T, yb), 2) for T, v in q.items()) >= 0)
print('Lemma 2 coverage', hist)
fail = 0
for k, (a, f) in cnt.items():
    ctl = k.startswith('CONTROL'); verdict = ('control fails as it must' if f else 'CONTROL DID NOT FAIL') if ctl else ('ok' if not f else 'FAIL')
    fail += (f == 0) if ctl else (f > 0); print('%-46s tests %7d  failures %6d  %s' % (k, a, f, verdict))
print('RESULT', 'ALL AS EXPECTED' if not fail else 'PROBLEMS %d' % fail)
