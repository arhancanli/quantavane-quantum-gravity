"""lcc_test.py calls a pair 'saturating' when the REDUCTION is balanced. That is not enough: needed is b_co=b_ci=b_oi=0. Example, valid because it is
a sum of two subadditivities: Q = I(B:c)+I(B:o) = 2S(B)+S(c)-S(Bc)+S(BcD)-S(cD) on parties c=C, o=O, B, D."""
import sys; sys.path.insert(0,'..'); import numpy as np; from lcc_test import test,bell
q={frozenset('B'):2,frozenset('C'):1,frozenset('CB'):-1,frozenset('CBD'):1,frozenset('CD'):-1}
print('old test on centre C, outer O:',test(q,'BCDO','C','O',np.random.default_rng(0),500),'| Bell values BC,BO,CO:',bell(q,'B','C'),bell(q,'B','O'),bell(q,'C','O'))
