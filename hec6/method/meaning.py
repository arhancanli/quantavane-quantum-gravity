"""What does a certificate made with the saturations of S say about OTHER vectors? Evaluate e = alpha - gamma on the 200,000 catalogued rays
(own swap, exact int64) and compare with q = sum of the saturated SSA instances of S. Theorem C predicts: q(r)=0 => e(r)>=0. argv: cert"""
import sys, os, json; H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np; from verify_cert import swapped, saturated
c = json.load(open(sys.argv[1])); N = c['N']; F = (1 << N)-1; e = np.zeros(F+1, np.int64); q = np.zeros(F+1, np.int64); W = swapped(c['target'], N, c['purifier'])
for J, a in c['alpha'].items(): e[int(J)] += a
for J, b, _ in c['cuts']: e[J] -= b
for J, K, U in saturated(W, N): q[J] += 1; q[K] += 1; q[U] -= 1; q[J & K] -= (J & K) > 0
P = __import__('os').environ['QG_ROOT']+'/external/czech/x/anc/HEC7_NBE_200000_Entropy_Vectors.txt'
R = np.loadtxt(P, delimiter=',', skiprows=1, dtype=np.int64); R = np.hstack([np.zeros((len(R), 1), np.int64), R]); perm = [0]*(F+1)      # relabel columns once
one = [0]+[1 << 0]*F; idx = np.zeros(F+1, int)
for m in range(1, F+1):
    v = [0]*(F+1); 
    X = 0
    for b in range(N):
        if m >> b & 1: X |= 1 << (N if b == c['purifier'] else b)
    idx[m] = X if not X >> N & 1 else (2*F+1) ^ X
assert [c['target'][i] for i in idx[1:]] == W[1:]
R = R[:, idx]; g = max(1, int(np.gcd.reduce(e))); E = R@e; Q = R@q; big = np.abs(e).max()*R.max()*F; assert big < 2**62
print('rays', len(R), '| q=0:', int((Q == 0).sum()), 'of these e<0:', int(((Q == 0) & (E < 0)).sum()), '| e<0 overall:', int((E < 0).sum()), '| min e', int(E.min()), '| least M on this list', float((-E[Q > 0]/Q[Q > 0]).max()) if (Q > 0).any() else None)
print('value on S itself', int(np.array(W)@e), 'q(S)', int(np.array(W)@q), '| saturated instances', len(saturated(W, N)))
b = np.array([((m >> i & 1) != (m >> j & 1 if j < N else 0)) for i in range(N+1) for j in range(i+1, N+1) for m in range(F+1)], dtype=np.int64).reshape(-1, F+1); print('Bell pairs: min e', int((b@e).min()), 'with q=0:', int((b@q == 0).sum()), 'of these e<0', int(((b@q == 0) & (b@e < 0)).sum()))
