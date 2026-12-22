"""exact39.check compares with the relabelled vector stored in the solution, not with the target argument. Recheck: the stored vector is the target
under this folder's own relabelling, and integer max-flows reproduce it."""
import sys, os, pickle, collections; H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path[:0] = [H, os.path.join(H, 'method')]; os.chdir(H)
from verify_cert import swapped; from test_decide import exact_yes
P = pickle.load(open('data/climb1_colgen.pkl', 'rb')); C = collections.Counter()
for i, (T, d) in sorted(P.items()):
    W = list(map(int, d['sol']['S'])); fr = [o for o in range(7) if swapped(list(T), 6, o) == W]; C['targets'] += 1; C['stored vector is the relabelled target'] += bool(fr); C['exact graph for the target'] += bool(fr) and exact_yes(list(T), 6, fr[0], d['sol'])
print(dict(C))
