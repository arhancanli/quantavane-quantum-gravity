"""Exact verifier for the 42 inequalities (standard library, integers only; it does not use the search program or its output log).
    python3 verify.py [--full] [folder]        folder (default certs/) must hold one file per case, <facet><party>.json
THE STATEMENT. facets7.json holds the 7 facets F_0..F_6 of arXiv 2611.21726, supplement B.3 (parties ABCDEFGO, S(R)=S(complement), F_i(S)=sum c_R S(R) >= 0).
Case (i,v): put S(R+v)=S(R) in F_i (party v emptied), collect equal regions, call the result e (a six-party functional: seven parties with the purifier),
and subtract the Bell part: e'' = e - (e(Bell_AB)/2) (S(A)+S(B)-S(AB)). Claim: e''(S) >= 0 for the min-cut entropies S of every graph.
THE CERTIFICATE. Write e'' as sum_J a_J S(J) - sum_K b_K S(K), a_J,b_K positive integers, every region named by the side without B.
Labels: all 0/1 vectors x indexed by the J with x_J <= x_J' if J is inside J', and x_J x_J' = 0 if J, J' are disjoint. For each label an integer vector (f_K(x))_K.
Tested: (0) a, b are the coefficients of e'' recomputed from facets7.json; (1) the label list is complete (enumerated here again); 0 <= f_K(x) <= b_K;
(2) the label of party p (x_J=1 iff p in J) has f_K = b_K if p in K, and 0 if not; (3) sum_K |f_K(x)-f_K(y)| <= a_J for labels x, y that differ only at J.
WHY IT PROVES THE CLAIM. Let W_J be the smallest minimum J-cut of the graph. J inside J' gives W_J inside W_J'; J, J' disjoint gives W_J, W_J' disjoint. So the
memberships of a vertex form a label. (3) for single flips gives (3') sum_K |f_K(x)-f_K(y)| <= sum_J a_J |x_J-y_J| for all labels, since any two labels x != y are
joined by single flips inside the list, each towards y: if some x_J=1, y_J=0, flip an inclusion-minimal such J (a smaller J' with x_J'=1 has y_J'=0 too, so it
would be a smaller choice); otherwise x <= y, flip a maximal J with x_J=0, y_J=1 (a larger J' has y_J'=1, hence x_J'=1; a disjoint J' has y_J'=0, hence x_J'=0).
--full tests (3') directly for all pairs. For t=1..b_K the vertices with f_K >= t form a K-cut by (2), so sum_K b_K S(K) <= sum over edges uv of
c_uv sum_K |f_K(u)-f_K(v)| <= sum_uv c_uv sum_J a_J |x_J(u)-x_J(v)| = sum_J a_J S(J)."""
import sys, json, os
def functional(facet, v):
    P = [p for p in 'ABCDEFGO' if p != v]; e = {}
    def add(R, c):
        R = frozenset(R) - {v}; R = frozenset(P) - R if 'B' in R else R
        if R: e[R] = e.get(R, 0) + c
    for R, c in facet: add(R, c)
    bell = sum(c for R, c in e.items() if 'A' in R)
    if bell % 2: raise ValueError('odd Bell value')
    add('A', -bell // 2); add('B', -bell // 2); add('AB', bell // 2); return P, {R: c for R, c in e.items() if c}
def label_set(pos):
    L = [()]
    for i, J in enumerate(pos): L = [x + (z,) for x in L for z in (0, 1) if all(not (J < K and z > y or K < J and y > z or not J & K and y and z) for K, y in zip(pos, x))]
    return L
def check(c, facets, full=False):
    i, v = c['case']; P, e = functional(facets[i], v); pos = [frozenset(J) for J, _ in c['positive']]; neg = [frozenset(K) for K, _ in c['negative']]
    a = [n for _, n in c['positive']]; b = [n for _, n in c['negative']]; mine = dict(list(zip(pos, a)) + [(K, -n) for K, n in zip(neg, b)])
    if any(type(n) is not int or n < 1 for n in a + b) or len(mine) != len(a) + len(b) or mine != e: return False, 'not the inequality of this case'
    L = label_set(pos); f = {tuple(int(z) for z in x): y for x, y in c['map'].items()}
    if len(f) != len(c['map']) or set(f) != set(L): return False, 'label list'
    if any(len(y) != len(b) or any(type(u) is not int or not 0 <= u <= n for u, n in zip(y, b)) for y in f.values()): return False, 'range'
    for p in P:
        if f[tuple(int(p in J) for J in pos)] != [n if p in K else 0 for K, n in zip(neg, b)]: return False, 'party ' + p
    dist = lambda x, y: sum(abs(u - w) for u, w in zip(f[x], f[y])); m = 0
    for x in L:
        for d in range(len(pos)):
            y = x[:d] + (1,) + x[d + 1:]
            if not x[d] and y in f:
                m += 1
                if dist(x, y) > a[d]: return False, 'flip'
    if full and any(dist(x, y) > sum(n for n, u, w in zip(a, x, y) if u != w) for k, x in enumerate(L) for y in L[:k]): return False, 'pair'
    return True, '%d labels, %d flips, %d positive, %d negative regions' % (len(L), m, len(a), len(b))
if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__)); arg = [x for x in sys.argv[1:] if x != '--full']; folder = arg[0] if arg else os.path.join(here, 'certs')
    facets = json.load(open(os.path.join(here, 'facets7.json'))); good = 0
    for i in range(7):
        for v in 'CDEFGO':
            c = json.load(open(os.path.join(folder, '%d%s.json' % (i, v)))); r = check(c, facets, '--full' in sys.argv) if c['case'] == [i, v] else (False, 'wrong case'); good += r[0]
            print(i, v, 'OK' if r[0] else 'REJECTED', r[1])
    print('exact certificates accepted: %d of 42' % good); sys.exit(good != 42)
