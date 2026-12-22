# QG1 lane 7: three incomparable negatives with five terminals   (Tue 22 Dec 2026, 15:19 to 16:01)

Labels: PROVED (full proof here, NOT yet refereed) / HAND / NUMERICAL / EXACT (integers). No odds. Files: hec6/lane7/.

## 0. Answer
1. PROVED, any t: **Theorem E.** Non-separating regions never matter. If the SEPARATING negative regions are covered by two chains, the Bell part can be subtracted, whatever
   non-separating regions (of either sign) e has. So case (ii) of STATE_QG1.md is gone: a bad facet has THREE PAIRWISE INCOMPARABLE SEPARATING negatives. Only case (i) is left.
2. The pure case at t = 5 for every N is **NOT decided**: no proof and no failure. No blind search of mine passed its control, so there is no search evidence at t = 5.
3. NUMERICAL: the smallest pure failure known has 8 terminals, not 6. The "six pairs" failure of lane 2 is not known to be pure: there the removed terminals became ordinary vertices.
4. PROVED: "pure" means: every component of G - K holds one terminal. The other cases are the 6 partitions of 5 with a block of size 2 or more (section 4).
5. EXACT negative: the simplest candidate for t = 5 (one graph around A plus one around B, glued at the terminals) is false, already with four terminals (section 5).

## 1. Theorem E (PROVED; referee 22 Dec 16:23 ACCEPT, INTERNAL_CHECK_E.md; the corrected E1, E2 and Lemma F are used below)
Notation: Y in T, S(ABY) = S(T - Y). "Separating" = contains exactly one of A, B, written AZ. K = the SMALLEST min cut of AB, w(M) = weight from M in K to V - K, 2g = I(A:B).
**Lemma S (small steps).** Change the weights inside K, up or down, new edges and new inner vertices allowed, by at most d. For d small enough S(Y) for every Y in T, and S(AB), do not change.
Proof. For nonempty M in K - {A,B}, K - M is not a min cut, so c(M,K-M) > w(M). There are finitely many M, so for small d this survives. If M consists of a nonempty old part M0 and new vertices, the same
bound for M0 gives it; if M has only new vertices, w(M) = 0 <= c(M,K-M). So for the new weights |d(K-M)| >= |dK| for all M in K - {A,B}. Let W be a cut for Y (Y in T, so A, B not in W), M = K & W.
Then |dW| + |dK| >= |d(W-K)| + |d(K-W)| and |d(K-W)| >= |dK|, so |dW| >= |d(W-K)|. No edge inside K leaves W - K. So S(Y) = min of |dW| over W disjoint from K, and those numbers did not change.
Y = T is S(AB). QED
**Theorem E.** Let e be valid with e(b_AB) = beta > 0, and let F be the family of all Z with AZ a negative region of e. Suppose F is a union of two chains. Then e - (beta/2) I(A:B) is valid. Any t, any
positive regions, any non-separating regions of either sign.
Proof. Fix S = S_G with g > 0. Let P be the list of positive separating regions AX of e. Add A and AT (AT has the same entropy as B) to P, and the empty set and T to F; F is still a union of two chains.
For x in [0,g] let R_x be the set of realisable S' with
   S'(AX) <= S(AX) - x for AX in P,   S'(AZ) >= S(AZ) - x for Z in F,   S'(Y) = S(Y) for all Y in T (this includes S'(AB) = S(AB)).
The realisable vectors form a closed (polyhedral) cone (Bao et al. 2015) and R_x is bounded (S'(AX) <= S'(A) + S'(X)), so there is a largest x with R_x nonempty. Suppose x < g. Take a graph G' for some S' in R_x. The regions A and AT are in
both lists, so S'(A) = S(A) - x, S'(B) = S(B) - x, and I'(A:B) = 2g' with g' = g - x > 0. Let K be the smallest min cut of AB in G'.
The proof of Theorem D (QG1_LANE4.md section 3) builds, for the lists P and F, new weights c' inside K (cube normal form) with S''(AX) <= S'(AX) - g' on P and S''(AZ) >= S'(AZ) - g' on F. That part uses only
the separating regions; "no non-separating negative region" was needed there only because S'' may be too small on the regions Y.
Put c_d = (1-d) c + d c' inside K. A cut that shows S''(AX) <= S'(AX) - g' is the coordinate cut H, for which c'(dH) <= c(dH) - g', so S_d(AX) <= S'(AX) - d g'. A min cut value is a concave function of the
weights, so S_d(AZ) >= (1-d) S'(AZ) + d S''(AZ) >= S'(AZ) - d g'. By Lemma S, for small d > 0, S_d(Y) = S'(Y) for all Y in T. So S_d is in R_(x+dg'), a contradiction. So x = g.
For S' in R_g: 0 <= e(S') <= e(S) - g*beta, since beta = (sum of coefficients of separating positives) - (sum of |coefficients| of separating negatives) and all other terms agree. QED
(Normal form: vertices of K with equal labels are contracted. This keeps S(AX), S(Y) and S(AB) and can only raise S(AZ), so it is allowed; a min cut of the contracted graph is one of the old graph, so K stays smallest.)
**Corollary E1 (reduction) [corrected by the referee].** Let P be nonempty and F0 = F with the empty set and T added. Suppose that in every graph with g > 0, K = smallest min cut of AB, there are weights inside K (new inner
vertices allowed) with S''(AX) <= S(AX) - g on P and S''(AZ) >= S(AZ) - g on F0. Then e with separating positives P and separating negatives F is fine for EVERY choice of non-separating regions. (Proof in INTERNAL_CHECK_E.md. "n = 0 may
be assumed" means: work with F0, not with F. That is not automatic at five terminals with the signed budgets (T).)
**Corollary E2** [wording corrected by the referee]. Let e be a facet, A, B any two of the t+2 terminals (the purifier allowed), e(b_AB) > 0, e not a multiple of I(A:B). Name each region that separates A from B by its side
containing A. Then three negative regions AZ1, AZ2, AZ3 have pairwise incomparable Z's. For five terminals there are 15 types of such triples up to renaming terminals and swapping A, B
(100 types of incomparable families of size >= 3; EXACT, families.py). Theorem K leaves 112 types of crossing triples; 97 of them have a non-separating member and are now covered unless a separating triple is there too.
**Check with what was known.** Lane 2's data that breaks Step 1 of 2C (n(23) = 4/3) has a repair, as E demands. Every failure found so far has n = 0 and three incomparable separating negatives.
**Test of Lemma S (EXACT, small_step.py):** 500 random graphs with g > 0, random changes of 1/400 unit inside K, a new vertex allowed: S(Y), S(AB) changed in 0 of 500 (separating entropies changed in 441).
Controls: large changes break it in 49 of 500; small changes inside the LARGEST min cut break it in 15 of 86. So "smallest" and "small" are both needed.
REFEREE, please check first: the use of Theorem D's LP for separating regions only, and the closedness step.

## 2. First-order data (PROVED from section 1)
**Lemma F.** Let S admit no extraction in the sense of R_x (x = 0 is the largest). Then in Farkas' certificate one may take: every H_i ANY min cut of AX_i; every p_Z an average of MIN cuts of AZ (times b_Z); and (H) with
EQUALITY on every edge of K of positive weight: sum_Z |p_Z(x) - p_Z(y)| = sum of z_i over the H_i that the edge xy crosses.
Proof. [Referee: "if" is what is shown and used.] A small step works if some change v has v(dH_i) <= -g on P and v(dU) >= -g for every min cut U of every AZ (other cuts have slack). So the certificate is z, p with (H) and beta > 0, nothing else. For the edges: and the change v of an edge has v >= 0 only where c = 0; elsewhere its sign is free, so its dual constraint is an equation. Two min cuts U, U' of the same AZ have no edge of positive weight between U-U' and U'-U, so all of them cross such an edge in the same direction; hence
the sum over cuts equals sum_Z |p_Z(x)-p_Z(y)|. QED
This is stronger data than lanes 2 and 4 used ((H) with <=, cuts U arbitrary). Not yet exploited.

## 3. The signed budgets (T) after the coordinator's correction
The closed formula p(x) = max_y [L(y) - t(y) + t(x and y)] is NOT used here. With the LEAST p >= L such that p and t - p are increasing (max over y and over cube paths from y to x of L(y) minus the decreases of t)
the signed step carries over. PROVED: with e = up + down (signed), t = a - up + down, (T) says exactly e <= t and t + e <= beta. L = max(0,(t+e)/2) at condition labels, t/2 at the top, 0 elsewhere.
 p(0) = 0 because the decreases from y to 0 are >= t(y) >= L(y); p(1) = beta/2 because L <= beta/2 = L(1); if x < x' then p(x') >= p(x) (going up costs nothing) and p(x) >= p(x') - (t(x') - t(x)). At a condition
label p - q = 2p - t >= 2L - t >= e. QED   EXACT (checkT.py): 20,000 data sets, 59,986 condition labels, 32,542 with e < 0: least function fails 0 times, closed formula fails 6,836 times.

## 4. Which graphs are pure, and the rule for ordinary boundary vertices
**Lemma C (PROVED).** K any min cut of AB, O a component of G - K. (a) O holds a terminal if it has positive boundary weight. (b) S(T) = sum over components of S(terminals in O). (c) If O holds exactly one terminal tau, O can be
contracted to tau without changing S. Proof. A max flow from {A,B} to T fills every boundary edge of K once, and its paths stay in one component after leaving K. This gives (a) and (b), and w(dO) = S(terminals in O). So in
(c) O is a min cut of tau. If W is a cut of X and tau not in X, then |dW| + |dO| >= |d(W-O)| + |d(O-W)| and |d(O-W)| >= |dO|, so W - O is as good; if tau in X use the complement. QED
EXACT (contract_check.py): 1,500 random graphs with g > 0: 0 exceptions to (a), (b); 598 contractions, S changed in 0.
So pure = every component holds one terminal = S(T) is the sum of the five S(tau). For t = 5 the non-pure cases are the partitions 2111, 221, 311, 32, 41, 5. Order them by this list: 2111 is the first non-pure case.
**Lemma O (PROVED; the inequality for an ordinary vertex).** Let s_tau = (b_k sigma_tau,k)_k be the corner of the box [0,b_1] x ... x [0,b_N] belonging to tau.
 (1) If a map f of the box into itself does not increase the l1 distance and fixes 0, b and every s_tau, then p may be replaced by f(p) at ALL vertices: it is again a family of fractional cuts with (H), and the cost does not grow.
     `fill` in Theorem D is such an f.
 (2) Let f be a map of the box that does not increase the l1 distance and fixes every s_tau (0 and b need not be fixed). Use psi at labels and f(p(v)) at outer vertices v. Then it is enough that for every boundary edge x-v, with r = p(v),
        sum_k |psi_k(x) - f_k(r)| - sum_k |p_k(x) - r_k| <= min(t, beta - t)(x),      t = z - sum psi_k increasing, psi_k increasing with the right ends.
 Proof. (1) as the filling step of Theorem D. (2) Outer edges do not get longer, terminals stay; put e(x) = max of the left side over the v at x; e <= t and t + e <= beta give p, q by the least function as in section 3. QED
 f = identity and all r is lane 4's (R); r only among the s_tau is (T), the pure case. Five enters through f: only five corners must stay fixed. MISSING: which f to use. For two chains f has a 2-dimensional image.

## 5. Exact negative: A and B must share inner vertices
Guess: for t = 5, pure, S(AX) - g = S1(T - X) + S2(X) with S1, S2 in the five-party cone (a graph around A and one around B, glued at the terminals). All facets known (372, rebuilt in hec5.py), so testable without vertex types.
FALSE, EXACT (split_cert.py): edges A-x, A-z, z-1, x-2, x-3, z-4, x-z of weight 1, B-z of weight 2; 5 isolated. S(A) = S(B) = 2, S(AB) = 4, g = 0. With F(X) = S(AX),
 e = -F(0) + F(23) + F(4) - F(24) + F(15) - F(135) - F(145) + F(1245) + F(1345) - F(12345) is a sum of 5 five-party facets on either side and e = -2 here.
(The first two versions, split5 to split8, tested graphs that were not pure, or skipped infeasible programs; their output is void.)

## 6. Search for a pure failure (NUMERICAL, m = 4 positives, all 32 or 2^t negatives allowed)
The checker finds lane 4's certified t = 8 graph failing (0.667). It is a test of one graph for all negatives at once (LP over cuts, fast.py + mc.cpp).
| search | control | result |
|---|---|---|
| descent from lane 4's 32 certified 4-cube failures (fromcert.py) | an added 9th terminal is found and removed again 32 of 32 | drop to 7 terminals: 0 of 256. All 32 have ONE label set: 0001 0010 0011 0100 0101 1000 1001 1110 |
| walk down from one of them (walk2.py) | 10 to 9: 8 of 39; 9 to 8: 11 of 49 | 8 to 7: 0 of 96 |
| blind starts, 9 labels (descend.py) | **0 of 1,528: FAILS its control** | says nothing |
| blind plateau walk (plateau.py), 8, 6, 10 labels | **0 of 3 walks at the known 8 labels: FAILS** | says nothing |
| blind seesaw on the six pairs | no control passed | 0 of 230, says nothing; 450 S4-symmetric weightings tried, none that is pure with g > 0 fails |
So no statement about t = 5 follows from search. The descent only says that this one label class looks minimal. Positives m >= 5 were not searched.
**On the brief's "six pairs of the 4-cube".** These six labels are pairwise incomparable, so Lemma 2 of lane 4 (reverse pairs between terminals) sees nothing there. I found no pure failure on them. If there is none, the pure case does not
separate 5 from 6, and five must enter in the non-pure cases of section 4.

## 7. Exact missing step for t = 5
Pure case: Lemma 2 extended to the whole cube. Five labels, (T) there, and increasing psi_k, t on ALL labels. Not proved: (a) extension from the five labels to the other labels (conflicts at labels without a terminal, such as one label
below three terminal labels), (b) labels with both roles. Next attacks:
1. Referee Theorem E. It is one page and removes case (ii).
2. Use Lemma F: equality in (H) on positive edges and p_Z made of min cuts. In lane 4's Lemma 2 this removes slack a(y) - a(x) - 2r along edges, and should give (b).
3. Non-pure 2111: only one outer piece O, with two terminals; in Lemma O f must fix five corners but only regions that separate those two terminals see the inside of O.
4. A blind start that finds the 8-label failure (theta starts as in lane 4, 1 of 109, with the fast checker), then t = 7, 6, 5.
5. Lean: Lemma S and Theorem E from Theorem D.

## 8. Run notes
One local process at a time. I stopped two of my own runs (pure_ctl.py, descend.py) because they were slow or had hit rate 0. Load 35 to 49. The governor paused pure_ctl.py once (15:38, load 49); I stopped it and rewrote the program about ten times smaller (cuts instead of flows). No jobs running.
