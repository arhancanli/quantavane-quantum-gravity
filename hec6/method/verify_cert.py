"""Independent verifier of a non-realisability certificate (METHOD.md, Theorem C). Standard library only; no floating point; shares no code
with the solver. usage: verify_cert.py cert.json [...]
Checks: (1) relabelled vector from the target; (2) its OWN enumeration of all labels (unit-propagation search, not the DFS of ntypes.cpp);
(3) every cut is a J-cut; (4) contraction on ALL pairs of labels; (5) strict violation. Prints VALID or the reason for failure."""
import json, sys
def swapped(S, N, o):                       # entropy vector when old party o plays the purifier; bit o then names the old purifier
    if o == N: return list(S)
    F = (1 << N) - 1; ent = lambda X: 0 if X in (0, 2*F+1) else (S[X] if not X >> N & 1 else S[(2*F+1) ^ X])     # X over N+1 parties
    out = [0]*(F+1)
    for m in range(1, F+1):
        X = 0
        for b in range(N):
            if m >> b & 1: X |= 1 << (N if b == o else b)
        out[m] = ent(X)
    return out
def saturated(S, N):
    F = (1 << N) - 1; out = []
    for J in range(1, F+1):
        for K in range(J+1, F+1):
            if J & K in (J, K): continue
            d = S[J]+S[K]-S[J | K]-S[J & K]
            if d < 0: raise ValueError('SSA violated: not realisable without any certificate')
            if d == 0: out.append((J, K, J | K))
    return out
def all_labels(S, N, limit=10**6):          # bit J of a label = x_J
    F = (1 << N) - 1; R = range(1, F+1); ALL = sum(1 << J for J in R)
    up = [0]*(F+1); down = [0]*(F+1); dis = [0]*(F+1)
    for J in R:
        for K in R:
            if J & K == J: up[J] |= 1 << K
            if J & K == K: down[J] |= 1 << K
            if not J & K: dis[J] |= 1 << K
    by = [[] for _ in range(F+1)]
    for J, K, U in saturated(S, N): by[U].append((1 << J, 1 << K, J, K))
    order = sorted(R, key=lambda J: (-bin(J).count('1'), J)); out = []
    def close(one, zero, J, v):             # set x_J = v and propagate; None if contradictory
        todo = [(J, v)]
        while todo:
            while todo:
                j, val = todo.pop()
                if val: one |= up[j]; zero |= dis[j]
                else: zero |= down[j]
                if one & zero: return None
            for U in R:
                if one >> U & 1:
                    for a, b, ja, jb in by[U]:
                        if zero & a and not one & b:
                            if zero & b: return None
                            todo.append((jb, 1))
                        elif zero & b and not one & a: todo.append((ja, 1))
                    if todo: break
        return one, zero
    stack = [(0, 0)]
    while stack:
        one, zero = stack.pop(); free = ALL & ~(one | zero)
        if not free:
            out.append(one)
            if len(out) > limit: raise ValueError('too many labels')
            continue
        J = next(j for j in order if free >> j & 1)
        for v in (0, 1):
            r = close(one, zero, J, v)
            if r: stack.append(r)
    return sorted(out)
def terminals(N): return [sum(1 << J for J in range(1, 1 << N) if J >> i & 1) for i in range(N)]+[0]
def verify(c):
    N, T = c['N'], c['target']; W = swapped(T, N, c['purifier']); lab = all_labels(W, N)
    if [format(x, 'x') for x in lab] != c['labels']: return False, 'label list differs from the verifier\'s own enumeration'
    pos = {x: i for i, x in enumerate(lab)}; tt = [pos[t] for t in terminals(N)]
    al = {int(J): a for J, a in c['alpha'].items()}
    if any(not isinstance(a, int) or a < 0 for a in list(al.values())+[b for _, b, _ in c['cuts']]): return False, 'coefficients must be non-negative integers'
    sides = []
    for J, b, U in c['cuts']:
        U = int(U, 16)
        if any((U >> tt[i] & 1) != (J >> i & 1 if i < N else 0) for i in range(N+1)): return False, f'cut for region {J} separates the wrong terminals'
        sides.append((U, b))
    n = len(lab); sig = [[b if U >> i & 1 else 0 for U, b in sides] for i in range(n)]; bits = [[a if x >> J & 1 else 0 for J, a in al.items()] for x in lab]; tight = 0
    for i in range(n):
        for k in range(i):
            l = sum(abs(p-q) for p, q in zip(sig[i], sig[k])); r = sum(abs(p-q) for p, q in zip(bits[i], bits[k]))
            if l > r: return False, f'contraction fails between labels {i} and {k}: {l} > {r}'
            tight += l == r
    lhs = sum(a*W[J] for J, a in al.items()); rhs = sum(b*W[J] for J, b, _ in c['cuts'])
    if not rhs > lhs: return False, f'no violation: {rhs} <= {lhs}'
    return True, f'N={N} labels {n} pairs {n*(n-1)//2} regions left {sum(a > 0 for a in al.values())} cuts {len(sides)} right side {rhs} > left side {lhs}'
if __name__ == '__main__':
    for f in sys.argv[1:]:
        ok, why = verify(json.load(open(f))); print(f, 'VALID: S is not realisable;' if ok else 'INVALID:', why, flush=True)
