"""usage: python3 check_facets5.py [facets_five_parties.json]     exit code 0 only if everything holds
The list has one representative of each class of facets of the five-party holographic entropy cone (Hernandez Cuenca, arXiv:1903.09148, in the form
of the public catalogue), up to permutations of A, B, C, D, E and the purifier O. We do not check that the list is complete; that is the theorem
of the cited paper. Checked: exactly one member is not superbalanced, and it is subadditivity."""
import json, os, sys, itertools
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')
D = os.path.dirname(os.path.abspath(__file__)); L = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, 'facets_five_parties.json')))['facets']
bad = []
for e in L:
    assert e and all(type(c) is int and c and set(R) <= set('ABCDE') and len(set(R)) == len(R) for R, c in e.items())
    if any(sum(c for R, c in e.items() if (p in R) != (q in R)) for p, q in itertools.combinations('ABCDEO', 2)): bad.append(e)
assert len(L) == 8 and len(bad) == 1, (len(L), len(bad)); e = bad[0]; plus = [set(R) for R, c in e.items() if c == 1]; minus = [set(R) for R, c in e.items() if c == -1]
norm = lambda R: frozenset(min(sorted(R), sorted(set('ABCDEO')-set(R)), key=lambda t: (len(t), t))); r = [norm(R) for R in plus]
assert len(e) == 3 and len(plus) == 2 and len(minus) == 1 and all(len(x) == 1 for x in r) and norm(r[0] | r[1]) == norm(minus[0]), 'the exception is not subadditivity'
print('8 classes; all superbalanced except', e, '(subadditivity)'); print('ACCEPTED')
