# QG1 lane 2: exactly four positive regions, five other terminals   (started Tue 22 Dec 2026, 13:17)

Labels: PROVED / HAND / NUMERICAL. No odds are given.

## 0. Scope (which numbers of regions are covered)
- Everything here is about valid inequalities whose separating positive regions are EXACTLY FOUR sets AX_1..AX_4 (AB may also be positive).
- One to three regions: Theorem A of QG1_LANE1.md (refereed 22 Dec, accepted with fixes, fixes applied).
- FIVE OR MORE regions: NOT covered by anything in this file. CLAIM(5) needs every number from four up. The seven explicit Ju-Czech
  facets have 8 to 10 separating positive regions; their (14) has four but is not a facet ((14) - I(A:D) is valid). So
  "four" is sharp for valid inequalities only, and settling four regions is a step, not CLAIM(5).
- A failure found at four regions and five terminals WOULD settle CLAIM(5) in the negative. Finding none settles nothing by itself.

## 1. Validated search (hec6/lane2/)
Method (homo.py): start from a failing LOCAL pattern in K, drawn blind on the 4-cube, where every boundary vertex is a terminal. Keep the
wanted labels as real terminals; turn the other ("virtual") terminals into ordinary vertices one at a time through
S_th(r,s) = (1-th) S(r,s) + th min_s' S(r,s'), th from 0 to 1. The defect h is linear in th, so th only grows (Dinkelbach steps, two LPs).
At th = 1 with h < 0 the virtual terminal is gone and the failure is still there.
Why the earlier searches missed: they alternate on h >= 0 and the Bell pair itself has h = 0, so every random start stops there. A plateau
walk of my own (plat.py) also gave 0 hits in 570 steps at six terminals: not validated, not used.
SIX-TERMINAL CONTROL, K4 label set, blind starts (seed 1, 200 s): 332 draws, 29 with a local failure, 12 of these 29 end in a failure
with only the six real terminals. Four later hits re-checked with ratio.extract (separate code): rho = 0.00 on each, four different graphs.

The sweep itself (sweep.py: random failing local pattern from a library of 41, random symmetry, then the homotopy) has its own control on the K4
label set: 5 failures in 15 starts (ctl6.py). Quote this rate, 1 in 3, next to the five-terminal counts.

### Five-terminal result (NUMERICAL): no failure found
Two terminals with the same label in all four regions can be merged, so the five labels are distinct: 148 classes up to permuting regions and swapping A
with B. In 21 of them the four regions form an antichain, in 127 two regions are nested.
| run | classes | starts | failures | control at six terminals |
|---|---|---|---|---|
| sweep, antichain | 21 of 21 | 208, at least 9 per class | 0 | 5 of 15 |
| sweep, nested | 127 of 127 | 169, only 1 or 2 per class | 0 | 5 of 15, but the K4 set is an antichain class: NO control for nested classes |
| remove one terminal from failing K4 graphs, 7 kicks each (last.py) | K4 minus a pair | 80 | 0; largest theta 0.2, reached 48 times | removing an added 7th terminal: 10 of 10 |
| sampled extreme inequalities (cover.py) | 21 antichain | 224 distinct in 483 samples | 0; 197 use at most three regions (Theorem A), 27 are covered by Theorem L, none is left over | - |
| the same, larger sample (sclass.py) | 21 antichain | 590 distinct in 3,360 samples | 0 failing; 93 use all four regions, 83 of these have at most one separated negative | - |
The nested row is thin and unvalidated; do not quote it as a search. At one real failure in three starts, 9 blind starts would miss a class as easy as K4 with
probability about 3 percent; a harder class could be missed much more easily. This is not a proof.
USEFUL FACT (PROVED, one line): if a graph is a failure for terminal set T it is a failure for T with any inner vertex added as a terminal, because only
lower bounds are added. So failing label sets are closed upwards, and a five-label class can fail only if all its six-label supersets fail.
Walk on failing label sets (chain.py, 62 chains): the only six-label class reached was K4 (10 times).

## 2. Theorem B. SUPERSEDED: its corollary is contained in Theorem L (PRIOR_ART.md, Tool 1: separated negatives forming a chain). Kept only as a
second, independent proof of the one-negative case (submodular sandwich instead of the locking theorem). Do not count it as a separate result.
Separated = separates A from B. Written without B on the A side: AX or AZ with X, Z in T; X or Z may be empty; the other terms are Y or ABY.
**Theorem B.** G a graph with terminals A, B, T; 2g = I(A:B); Z0 one fixed subset of T. There is a graph G' with
 S'(AX) <= S(AX) - g for EVERY X in T;  S'(AZ0) = S(AZ0) - g;  S'(Y) = S(Y) and S'(ABY) = S(ABY) for every Y in T.
**Corollary.** Let e >= 0 be valid with e(b_AB) > 0 whose separated negative terms are all multiples of one region (or absent). Then
e - (e(b_AB)/2) I(A:B) >= 0 is valid. So a facet with e(b_AB) > 0 other than subadditivity has at least TWO distinct separated negative
regions (and at least four distinct separated positive ones, by Theorem A).
Proof of the corollary. e(S) - e(S') >= g (sum of separated positive coefficients - coefficient of AZ0) = g e(b_AB), and e(S') >= 0.
**Proof of Theorem B.** K = smallest min cut of AB, E = its boundary edges with weights w, so w(E) = S(AB). Subdivide each boundary edge just
outside K, so that every s in E is a possible set of boundary edges whose outer end lies on A's side.
 F(s) = min over U in K, A in U, B not in U, of [edges inside K cut by U] + [w(e) over boundary edges e whose inner end is in U and e not in s,
 or inner end not in U and e in s]. This is a partial minimum of a cut function, so F is submodular. o_X(s) = cheapest cut outside K with
 X on A's side and boundary pattern s; also submodular. S(AX) = min_s F(s) + o_X(s). F(empty) = S(A) and F(E) = S(B), because the min cuts of A
 and of B can be taken inside K.
 phi(s) = S(A) + w(s) - F(s) is supermodular, phi(empty) = 0, phi(E) = S(A)+S(AB)-S(B) = 2(S(A)-g).
 psi(s) = S(A) + w(s) + o_Z0(s) - S(AZ0) is submodular, and phi <= psi because F(s)+o_Z0(s) >= S(AZ0). Lower psi at the two ends to 0 and
 phi(E); a submodular function stays submodular when its values at the empty and the full set are lowered.
 Frank's sandwich theorem gives a modular mu with phi <= mu <= psi, mu(empty) = 0, mu(E) = phi(E). Put f = mu/2.
 0 <= f <= w: mu(e) >= phi(e) = S(A)+w(e)-F({e}) >= 0, and mu(e) <= phi(E)-phi(E-e) = w(e)+F(E-e)-F(E) <= 2w(e), since moving one edge
 changes F by at most w(e).
 G': delete everything inside K; join A to the outer end of each e with weight f(e) and B with weight w(e)-f(e).
 A cut with A on one side, B on the other and pattern s costs f(E-s) + (w-f)(s) + outside = S(A) - g + w(s) - mu(s) + outside.
 Since mu >= phi this is <= F(s) - g + outside: with the best s for AX, S'(AX) <= S(AX) - g. Since mu <= psi it is >= S(AZ0) - g for Z0.
 A cut with A and B on the same side, away from Y, costs w(s) + outside, the same as in G with K on that side; the min cut of Y in G avoids
 K, so S'(Y) = S(Y). Complements give ABY and AB. QED
Check (lane2/thmB.py): 150 random graphs (5 other terminals, 4 inner vertices, 61 with at least 3 inner vertices in K), f from an LP, all 127
entropies of G' compared by brute force: 0 violations. For TWO random regions Z0, Z1 a star fails to exist in 31 of 150, so the star
argument stops exactly at one.
The sandwich itself does not help with two (it stops at one); the interval budgets do: section 2C.

## 2C. Theorem C (PROVED; checked line by line by the coordinator 22 Dec 14:3x, one fix applied, hec6/coord_thmC.py exact on 1,500 data sets). Two separated negative regions, incomparable or not, and no other negative region.
Covers: ANY number of positive regions (separated or not), any t. Does NOT cover inequalities with a non-separated negative region.
**Theorem C.** Let e >= 0 be valid, written without B, with e(b_AB) > 0, and let its negative regions be only AZ1 and AZ2. Then
e - (e(b_AB)/2) I(A:B) >= 0 is valid.
**Proof.** *Set-up as in Theorem A.* AX_1..AX_m = the positive separated regions, any m. Normal form of K on the m-cube, w(x) = boundary weight at inner
label x, H_i = {x_i = 1}. Let f_k(U) = S(AZ_k) - min over boundary patterns s of [w(U sym.diff. s) + o_k(s)], o_k = cheapest outside cut for Z_k. The bracket
is submodular in (U,s), so f_k is supermodular. Enough: c' >= 0 on the cube edges with c'(dU) >= f_k(U) - g (k = 1,2; all U with A in, B out) and
c'(dH_i) <= c(dH_i) - g. (Regions Y only need S'(Y) <= S(Y): the old min cut of Y avoids K. The same for AB.)
*Duality.* If there is no such c' there are y_{k,U}, z_i >= 0 with sum y [edge in dU] <= z_i on every edge of direction i and
 sum y_{k,U} (f_k(U) - g) > sum z_i (c(dH_i) - g).   Put b_k = sum_U y_{k,U}, |z| = sum z_i, beta = |z| - b_1 - b_2 (>= 0, chain from A to B).
Replacing U, U' of the same k by their union and intersection does not lower sum y f_k and does not raise any edge sum, so the U of each k form a chain:
they are given by numbers p_k(x) in [0,b_k] (x lies in the first p_k(x) of the mass b_k), p_k(0) = 0, p_k(1) = b_k, and
 (H) |p_1(x)-p_1(x')| + |p_2(x)-p_2(x')| <= z_i for neighbours x, x' in direction i. Write z(x) = sum of z_i over x_i = 1.
*Goal.* Find functions psi_1, psi_2, p, q on the cube, all monotone and 0 at 0, with sum z(x) everywhere, psi_k(1) = b_k, p(1) = q(1) = beta/2, and
 (G) p(x) - q(x) >= |psi_1(x)-p_1(x)| + |psi_2(x)-p_2(x)|.
*Why (G) finishes.* Cut the total mass |z| into four intervals of lengths b_1, b_2, beta/2, beta/2. Each point om gives U'_om = {x : om lies in the initial
 piece of its interval at x}, A in, B out, and every cube edge of direction i is crossed by mass exactly z_i. So sum z_i c(dH_i) = integral of c(dU'_om). On interval k:
 c(dU') >= f_k(U') >= f_k(U_om) - w(U_om sym.diff. U'). On the third interval (p) U' is used as a cut for B, on the
 fourth (q) as a cut for A: c(dU') >= S(B) - w(inner - U'), resp. S(A) - w(U'). [Coordinator, 14:3x: first printed the other way round, which gives the wrong sign.]
 With S(A)+S(B) = 2g + w(inner) the sum is >= sum y f_k + beta g + sum_x w(x) [p - q - |psi_1-p_1| - |psi_2-p_2|] >= sum y f_k + beta g. Since
 beta g = g(|z| - sum y), this contradicts the choice of y.
*Step 1, adding only.* There are monotone f_1, f_2 with f_k >= p_k, t_f = z - f_1 - f_2 monotone, f_k(0) = 0, f_k(1) = b_k (so f_1 + f_2 <= z).
 f_1(x) = max of p_1(y) over y <= x. By (H) it grows by at most z_i, so tau = z - f_1 is monotone. f_2(x) = max over y and over cube paths from y to x of
 p_2(y) minus the decreases of tau along the path. Then f_2 is monotone, grows by at most the growth of tau, and f_2 >= p_2. f_2(1) = b_2 is clear.
 f_2(0) = 0: every path from y to 0 has decreases >= tau(y), and p_2(y) <= tau(y), that is f_1(y) + p_2(y) <= z(y): if f_1(y) = p_1(y'), y' <= y, then
 p_1(y') + p_2(y) <= p_1(y') + p_2(y') + z(y) - z(y') <= z(y) by (H).
*Step 2, removing only.* Step 1 for b_k - p_k(complement of x) gives monotone g_k <= p_k with (b_1-g_1)+(b_2-g_2) <= z(complement of x), z-g_1-g_2 monotone.
*Step 3.* psi_k = (f_k+g_k)/2, t = z - psi_1 - psi_2, e = |psi_1-p_1| + |psi_2-p_2|. The added part is <= sum (f_k-p_k)/2 <= (z-p_1-p_2)/2 and the removed part is
 <= (z(complement) - sum (b_k-p_k))/2. These two bounds say exactly e <= t and t + e <= beta.
*Step 4.* L = (t+e)/2, p(x) = max over y and paths from y to x of L(y) minus the decreases of t; q = t - p. Both are monotone and p >= L is (G). p(0) = 0 since decreases
 to 0 are >= t(y) >= L(y). p(1) = beta/2 since L <= beta/2 = L(1). QED
Check (lane2/thmC.py): the explicit formulas on 920 data sets (cubes of dimension 3, 4, 5; 121 with a reverse pair): largest violation of any property 1.5e-12.
**Where it stops.** (a) Non-separated negative regions add n(x) = mass of non-separated cuts through x. Then f must also keep t_f >= n, and Step 1 is FALSE:
 p_1(13) = p_2(12) = n(23) = 4/3, all other values 1/3 (0 at the ends), z_i = 1 forces 4 > 3 at label 123. For that data a repair exists, but not of the form (f+g)/2.
 (b) Three separated negatives: the same numbers with p_3 in place of n. NUMERICAL, NOT VALIDATED (twoneg.py): no failing data for 2 to 6 negatives with n allowed on the
 4-cube in 600 to 2,300 climbs each; the search has never been shown to find a failure, so this counts for nothing.
NUMERICAL guide (minneg.py, minloc.py; greedy, so upper bounds on the true minimum): with four positive regions the smallest failures found use 7 separated negatives
 when every boundary label is a terminal and 8 with the six K4 terminals, and NO non-separated negative region in any of 28 cases. So the case with n = 0 is where
 all failures seen so far live.

## 3. Budgets for four regions (HAND, cleaner form of the local problem)
In the dual, P(x) = events at cube label x, |Om_sep| = |z| - beta, beta = e(b_AB). Adding the two free blocks of size beta/2 as nested
intervals removes the size problem whenever P is monotone (Step 4 of 2C). In general label x may ADD at most a(x)/2 and REMOVE at most a'(x)/2, where a, a' are the
slacks of |P(x)| <= z(x) and of its mirror image, and the two budgets are independent. A reverse pair x < y has size <= a'(x)/2 and
<= a(y)/2. So each reverse pair is served whole by "remove at x" or by "add at y", and each label serves one unit of each kind.
A NON-terminal single with three terminal pairs above it needs 2 of the 3 pair units (it absorbs one); with two it needs none.
**Supply-demand rule** (lane2/rule.py, only a heuristic): a label set fails when these demands cannot be matched to supplies.
What it gets right: no failing set with 5 labels or fewer, and one minimal failing set with 6, the six pairs (demand 8, supply 6). At 7 labels
the walk of section 1 reached three classes that do not contain the six pairs (16, 3 and 1 times; the last two were NOT found again in 7 and 8 direct starts,
so treat them as unconfirmed):
 - {0001, 0010} and the five pairs other than 0011: predicted (demand 8, supply 7);
 - {0001, 0010, 0100, 0111, 1001, 1010, 1100}: NOT predicted by the code, which leaves out direct single < triple demands; counted by hand
   with them, demand 8, supply 7;
 - {0001, 0010, 0011, 0101, 0110, 1001, 1100}: NOT predicted (the code gives demand 7, supply 7), found once by the walk. So the rule is
   incomplete: a non-terminal label can also see a terminal through another non-terminal label.
So the rule's "nothing fails at 5" is a guide, not an argument. Also not proved: that a matching always gives a repair (increments along edges).

## 4. What is settled for EXACTLY FOUR positive regions and five other terminals, and the exact gap
Any valid inequality with e(b_AB) > 0 whose Bell part cannot be subtracted must have (with Theorem A, Theorem L and Theorem C)
 - at least four separated positive regions, and
 - two incomparable separated negative regions, and
 - at least THREE distinct negative regions in all (either a third separated one or a non-separated one).
None of these three statements uses t = 5, and the last two hold for every number of positive regions.
Lemma M (four regions, t = 5) is NOT proved, neither part (i) nor part (ii), and the (3,3,3) theta pattern was not reached.
**Missing, in order**
1. Two separated negatives together with non-separated ones: replace Step 1 of 2C by a repair that keeps t >= (z - p_1 - p_2 + n)/2. In the variables of 2C this is
   three monotone functions with a modular sum and given lower and upper bounds. Two such functions are a shortest-path problem; three are not.
2. Three or more separated negatives: Step 1 is false as it stands. This is where "each label serves one unit of each kind" (section 3) must be used.
3. "A feasible matching always gives a repair" (section 3): NOT proved. If proved, it would cover four positive regions with every boundary label a terminal. It
   would still need a rule for non-terminal labels, which is the only place where t = 5 enters.
**Next attacks**: (1) above by averaging over more than two one-sided solutions; a validated version of twoneg.py, started from the 7-negative failures of
minloc.py; a control for nested classes, or a proof that a nested pair among four regions reduces to Theorem A.
Files: hec6/lane2/ (mc5.cpp, homo.py, sweep.py, ctl6.py, last.py, chain.py, sclass.py, cover.py, thmB.py, thmC.py, twoneg.py, stop2C.py, minneg.py, minloc.py).
No jobs running. (Finished Tue 22 Dec 2026, 14:26)
