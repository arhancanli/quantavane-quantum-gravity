# QG1 state: is every six-party holographic entropy inequality (other than subadditivity) superbalanced?  (22 Dec 2026)

## Statement to prove or refute
G: finite graph, weights >= 0, terminals A, B and a set T of t others (one is the purifier). lam(X) = min cut of X.
2g = I(A:B) = lam(A)+lam(B)-lam(AB). CLAIM(t): the vector S' = lam - g*[X separates A from B] is again the min-cut vector
of some graph. CLAIM(t) for N = t+1 parties <=> every facet e of the N-party cone with <e, b_AB> > 0 is I(A:B) >= 0.
- t <= 4 (N <= 5): true, since those cones are completely known (all other facets superbalanced).
- t = 6 (N = 7): FALSE (Ju-Czech, arXiv 2611.21726; our solver agrees on catalogue row 1: LP lower bound 0.056 > 0).
- t = 5 (N = 6): OPEN according to Ju-Czech, 16 Nov 2026. This is QG1.

## Reduction (HAND, not refereed)
Let K = smallest min cut of AB, w = weights of its boundary edges dK, Z = the rest. Regions disjoint from A, B never cut K.
Replace K by two stars: A joined to each boundary edge e with weight f(e), B with w(e)-f(e). The demand graph (A-B: g, A-e: f,
B-e: w-f) is a union of two stars, so by the two-star multiflow theorem (Papernov) the cut condition decides which f are
routable. With s = the boundary edges whose outer end is on A's side, put
  g_in(s)  = cheapest split of K with A | B given s (submodular),   h(s) = max over X in T, U in Z inducing s of [lam(AX) - outer(U)].
Star replacement works <=> there is a modular mu with h <= mu <= g_in (mu(empty)=lam(A), mu(all)=lam(B), 0<=f<=w then automatic).
Each h_X is supermodular but the max over the 2^t sets X is not: h_X(s)+h_Y(s') <= h_{X|Y}(s|s') + h_{X&Y}(s&s') + CMI term.
A star (no inner vertex) is not always enough: see the failing merges below. So a proof must allow inner vertices in K'.

## Evidence so far (numerical LP decisions unless marked exact)
- 3,807,774 catalogued six-party extreme rays: only the Bell pair has any I(i:j) > 0 (exact integers).
- 4,939 random six-party graphs of the Ju-Czech shape with I(A:B) > 0: all repairable on their own vertices.
- Ju-Czech graph with two parties merged: 11 of 15 repairable on own vertices; D+F, E+G, E+F realisable with extra vertices;
  D+G (mirror image of E+F) not separately finished.
- Hill climb: 39 further targets not repairable on own vertices: ALL 39 realisable, exact integer graphs, two programs.
  Use colgen.colgen(S,N) (seconds) instead of inout on the full type set.
- Read README.md (22 Dec 13:1x) for the merge hunt, the tree caution, Theorem A and which searches are NOT validated.
- Controls: GHZ states -> not realisable; Ju-Czech row 1 minus Bell -> not realisable; row 1 itself -> realisable.

## Lane 1 result (22 Dec 12:52; full text QG1_LANE1.md). CLAIM(5) still OPEN, no counterexample.
- PROVED (needs a fresh referee): Theorem A. At most three separated positive regions AX_i => Bell part can be subtracted, any t.
  So a non-superbalanced facet has >= 4 of them; Ju-Czech's (14), a valid inequality but NOT a facet, has exactly 4; their facets have 8 to 10.
- Reduction above re-derived: holds, but "star works <=> sandwich" is only "<=".
- NUMERICAL: at four regions failure appears exactly when the pair graph has two cycles (8 patterns). HAND: 5 points carry 2 triples
  pairwise sharing <= 1 point, 6 points carry 4; that is where 5 and 6 differ.
- batch_1 finished 12:26: 25 of 26 realisable, target 22 timed out (undecided).
- Missing: Lemma M (QG1_LANE1.md section 5). Next: its part (i) for m = 4; theta pattern (3,3,3); (B3) with G emptied.
- Scripts: hec6/lane1/.

## Proved so far (22 Dec 14:1x)
- Theorem A (QG1_LANE1.md section 2; referee ACCEPT WITH FIXES; PROVED IN LEAN 4, lean/, statement read by the coordinator): a facet with e(b_AB) > 0 other than subadditivity has at least 4 distinct
  positive regions separating A from B. Any t.
- Theorem L (PRIOR_ART.md, Tool 1; checked line by line by the coordinator, who did not write it; PROVED IN LEAN 4 by a second route that
  does not use the locking theorem, LEAN_THML.md): if the NEGATIVE regions separating A
  from B form a chain, the Bell part can be subtracted. Any t. So such a facet also has two incomparable negative regions.
  It is a short corollary of the Karzanov-Lomonosov locking theorem: say so wherever it is used. It contains lane 2's one-negative case.
- Theorem B (QG1_LANE2.md section 2; contained in Theorem L, different proof by Frank's sandwich): one negative region, all positives at once.
- A "no" from the solver counts only with a certificate checked by hec6/method/verify_cert.py.
- Theorem C (QG1_LANE2.md 2C; checked by the coordinator, one fix; PROVED IN LEAN 4, LEAN_THMC.md, statement read by the coordinator): if the only negative regions are AZ1 and AZ2 (comparable or not),
  the Bell part can be subtracted. Any number of positive regions, any t.
- Theorem W ("wedge theorem"; QG1_LANE3.md section 1, called Theorem B there; checked by the coordinator and by a referee, INTERNAL_CHECK_W.md:
  48,782 of 48,782 random graphs extracted, Ju-Czech's graph fails as it must; PROVED IN LEAN 4 with the corollary, LEAN_THMW.md, statement read by the coordinator). K a min cut of AB, I = G[K - {A,B}]. If every component of I has at most one loop, the whole Bell part comes out by lowering
  weights inside K. Any regions, any t. Sharp: Ju-Czech's graph has exactly two loops. So every graph that shows a failure has a
  component of I with at least two loops. It contains Ju-Czech's tree theorem.
- Theorem D (QG1_LANE4.md section 3; checked by the coordinator 15:2x, hec6/coord_thmD.py; PROVED IN LEAN 4, LEAN_THMD.md, statement read by the
  coordinator; Dilworth for width two and the corollary "three pairwise incomparable negatives" too, lean/QGDil.lean). If NO negative region is non-separating and the
  separating negative regions are covered by TWO CHAINS, the Bell part can be subtracted. Any t, any positives. Contains Theorem C.
- Theorem K (PRIOR_ART_2.md, top; checked by the coordinator 15:4x, prior_art/coord_lock.py). Let the negative regions of e, of ANY kind,
  contain no three pairwise CROSSING members (X, Y cross if X-Y, Y-X, X&Y and the complement of X|Y are all nonempty). Then e is valid iff
  e >= 0 on every Bell pair, and all Bell parts can be subtracted. Proof: lock the negative regions and the single parties by the
  Karzanov-Lomonosov theorem; then e(S) >= sum f_pq e(b_pq). It contains Theorem D (for regions separating A from B, crossing =
  incomparable). STATUS OF CLAIM: a short corollary of a known theorem, method known in this field since Headrick-Held-Herman
  2008.03197. Claim it only as a corollary. Theorem D stays useful as a Lean proof that does not use locking.
- Theorem E (QG1_LANE7.md section 1; checked by the coordinator and by a referee, INTERNAL_CHECK_E.md:
  ACCEPT; exact tests 4,000 of 4,000 and 1,044 of 1,044, controls fail as required; PROVED IN LEAN 4, LEAN_THME.md, with the three-incomparable corollary, statement read by the coordinator;
  kernel replay PASSED 22 Dec 17:02 with all 26 files, hashes identical). If the SEPARATING negative regions are
  covered by two chains, the Bell part can be subtracted, WHATEVER non-separating regions e has. Any t. Contains Theorems L and D.
  STATUS OF CLAIM (corrected 22 Dec, INTERNAL_CHECK_PAPER_2.md point 1, checked by the coordinator): it IS a corollary of the Karzanov-Lomonosov locking theorem plus
  the small-steps lemma. Lock A, B and the AZ; A-B paths of value >= g stay inside K, because S(A)+S(B) = 2 f_AB + f_AT + f_BT and
  f_AT + f_BT + 2 f_AB(outside) <= S(AB); remove g of them, a small step at a time. The statement was not found in print; the tool is known. So a bad facet has three pairwise incomparable separating
  negatives (then they cross pairwise too, so this is stronger than the use of K below).
- SHARP (EXACT): with pairwise incomparable negatives the statement fails for 4 of them at t = 8 (re-checked from scratch by the coordinator)
  and for 3 of them at t = 10 (lane 4's two programs). So no argument for every t can go further; five must enter now.
- REMAINING for CLAIM(5). With five other terminals a bad facet e has at least 4 positive regions separating A from B (A) and three
  pairwise incomparable negative regions separating A from B (E); 15 types of such triples up to symmetry (lane 7, EXACT).
  Every graph showing the failure has two loops in one component of I. None of A, L, B, C, D, W uses "five" (all are in Lean 4, statements read by the coordinator; kernel replay PASSED on Kaggle 22 Dec 16:10 for all of them:
  23 files, hashes identical to lean/, fresh build, leanchecker exit 0; Theorem E came later, see its entry). Lane 3 (HAND): five must
  enter through vertices outside K that are not terminals; open special case Q5 (QG1_LANE3.md section 5). Trade-off seen so far: fewer
  incomparable negatives need more terminals (3 at t = 10, 4 at t = 8, 7 or 8 at t = 6).
- EXACT (22 Dec, evening): the seven published seven-party facets with one other party emptied, 42 five-terminal inequalities, all stay valid after
  removing the Bell part: integer contraction maps, two checkers (paper/anc/emptied, EXACT42.md). Known to Ju and Czech without published data.
- NUMERICAL guide: every failure found so far lives where NO negative region is non-separating; the smallest ones found use 7 or 8
  separating negatives. Lane 2's validated search (hit rate 12 of 29 and 5 of 15 at six terminals): 208 starts on the 21 antichain
  classes of five terminals with exactly four positive regions, 0 failures. Nested classes have no control: not evidence.

## Tools
bellx.reweight(N,n,W) own-vertex repair; rt.best_types(S,N,limit) vertex types; inout.inout(S,N,types,tlimit) decision
(lo > 0 = no, up ~ 0 = yes). 

## Stopped lines (nothing in them counts)
- Two-loop wedges (QG1_LANE6.md, hec6/lane6): stopped on 22 Dec 2026 before it was finished. UNREVIEWED. Its open item, 42 classes, is listed in
  hec6/kaggle_hunt/t42.json and packaged in hec6/kaggle_42. The package was never launched; one case was run as a local test.
- The 15 types of triples of incomparable negative regions at five terminals: not started. All 15 are open.
