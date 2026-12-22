> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Referee report on QG1_LANE7.md sections 1 and 2 (Lemma S, Theorem E, Corollaries E1, E2, Lemma F)   22 Dec 2026, 16:12 - 16:23

I read QG1_LANE7.md sections 0 to 3, QG1_LANE4.md sections 2 to 4, section 2C of QG1_LANE2.md, the proof of Theorem A. No code of hec6/lane7 was opened or run.

| statement | verdict |
|---|---|
| Lemma S | **ACCEPT** (and it is true for upward changes of ANY size) |
| Theorem E | **ACCEPT** (three clarifications, no gap) |
| Corollary E1 | **ACCEPT WITH FIXES**: the empty set and T must be in F in the hypothesis. As printed it is not proved |
| Corollary E2 | **ACCEPT WITH FIXES** (naming of regions; counts 15, 100, 112, 97 confirmed) |
| Lemma F | **ACCEPT WITH FIXES** ("iff" must be "if"; the equality needs one line) |

## Lemma S
Every step holds. K smallest gives c(M,K-M) > w(M) for each nonempty M in K - {A,B}, strictly, and there are finitely many M.
- *New inner vertices.* M = M0 plus new vertices: c(M,rest) >= c(M0,K-M0) over the old edges alone, w(M) = w(M0). Only new: w(M) = 0. Uses that new vertices have no edge to V - K, which "inner" says.
- *Weights up.* Only decreases can hurt: c(M,K-M) can only grow when a weight grows. So d is needed for decreases only.
- *Subdivided edges.* Laying an edge along a cube path never lowers c(M,K-M) for a set M with a nonempty old part, and new labels have w = 0, so the same two lines apply. (Theorem E does not even need this, below.)
- *Uncrossing.* |dW|+|dK| >= |d(W-K)|+|d(K-W)| is posimodularity; K-W contains A and B and no other terminal; W-K still holds all of Y because K holds no terminal of T. The edges of d(W-K) all
  have an end outside K and are not inside K. Y = T gives S(AB). Holds.

## Theorem E
- *Theorem D's construction.* Re-derived line by line, including Steps 1 to 4 of 2C for the two grouped sums P_1, P_2 and P_1(x)+P_2(y) <= z(x or y). Its Farkas system has only the rows H_i (P) and cuts of AZ (F). The regions
  Y and S(AB) of the NEW graph appear nowhere; S(A)+S(B) = 2g + S(AB) is used for the OLD graph. The lists P and F may overlap (A and AT are in both) and need no relation to e.
  So nothing about non-separating negatives is used silently. What D does not give is S''(Y) >= S(Y), and that really fails: S''(Y) < S(Y) for some Y in 905 of 1,044 full steps (d = 1) of my program.
- *Adding A, AT to P and the empty set, T to F.* The empty set and T are comparable with everything, so F stays a union of two chains. S(AT) = S(B). On R_x this gives S'(A) = S(A)-x, S'(B) = S(B)-x, hence g' = g-x exactly.
- *Normal form.* Contraction alone is enough, and then the new cube labels start with weight 0. In D's last step only sum over pairs c(x,y)(|d psi_1|+|d psi_2|+|dp|+|dq|) <= sum c(x,y) z-distance is needed, and that holds for any
  pair of labels (go through the meet x and y). Contraction keeps S(AX) on P, S(Y), S(AB), and raises S(AZ) only; A, AT are in P, so g' is kept. A min cut of the contracted graph pulls back to a min cut that contains K: K stays smallest.
- *Convex combination.* AX: EXACT and linear, through the one cut H_i, which is a min cut of AX_i in the old weights and satisfies the LP row c'(dH_i) <= c(dH_i) - g'. Concavity could not give this (it points the wrong way). AZ: concavity,
  both weightings on the same vertex set. Y and AB: Lemma S. All three are used in the right direction, for d <= 1 and below Lemma S's bound.
- *Largest x.* {(x,S') : 0 <= x <= g, S' in R_x} is compact. Closed: vertices with equal labels in chosen min cuts of all regions can be merged, so a fixed number of vertices suffices, so the realisable vectors are a finite union of polyhedral cones. Bounded: S'(AW) <= S'(A)+S'(W) = S(A)-x+S(W) for ALL W,
  also regions in neither list; this uses A in P. Nonempty at x = 0. So the largest x exists, and x + dg' <= g.
- *Final count.* e(S') <= e(S) - g(sum of separating positive - sum of |separating negative|) = e(S) - g beta, e(S') >= 0, 2g = I(A:B). Correct.
Clarifications to print (not gaps):
 1. "Name every separating bipartition once, by its side containing A, and collect like terms; coefficient, positive and negative refer to the collected form."
 2. "Normal form = contraction of equal labels; the other cube labels are added with weight 0; c is the contracted graph's weight, S_d is computed in it, and S~(AZ) >= S'(AZ)."
 3. "The set of pairs (x,S') is compact" in place of "R_x is bounded, so there is a largest x".

## Corollary E1
*Broken step.* "Same proof": the proof needs g' > 0 for a graph G' in R_x with x < g. That came from the empty set and T being in F. If the hypothesis is only for the printed (P,F), S'(A)+S'(B) may drop faster than 2x, g' may be 0, and the
iteration stops. I have no counterexample, only no proof. (A and AT in P are NOT needed.) **Corrected text:**
> **Corollary E1.** Let P be nonempty and F0 = F with the empty set and T added. Suppose that in every graph with g > 0, K = smallest min cut of AB, there are weights inside K (new inner vertices allowed) with S''(AX) <= S(AX) - g on P and
> S''(AZ) >= S(AZ) - g on F0. Then e with separating positives P and separating negatives F is fine for EVERY choice of non-separating regions.
> Proof. Define R_x with P and F0. It is bounded: S'(A) <= S'(AX)+S'(X) for one X in P. For G' in R_x, 2g' = S'(A)+S'(B)-S(AB) >= 2(g-x) > 0. The step gives a member of R_(x+dg') for small d with dg' <= g-x. Rest as in Theorem E.

When it is free: if (R) of lane 4 is solved for all data with N functions, {empty, Z, T} is a chain and can be filled as one function. When it is NOT free: at t = 5 with condition (T), whose signs use the values p_Z at the terminals; there the grouped
function has other terminal values. So "n = 0 may be assumed" means: work with F0, not F. NUMERICAL hint that it may be harmless: on the t = 8 graph, 8 minimal infeasible families, none contains the empty set or T.

## Corollary E2
Does the facet have to be written without B? No, that is a naming rule, but some rule is needed. Regions named B Z' must be renamed A(T-Z') before testing incomparability; swapping A and B complements all Z and keeps incomparability. In the usual form
(no region contains the purifier) each bipartition occurs once already. May A or B be the purifier? Yes: the theorem treats all t+2 terminals alike; then "subadditivity" is its purified form, Araki-Lieb. **Corrected text:**
> **Corollary E2.** Let e be a facet, A, B any two of the t+2 terminals (the purifier allowed), e(b_AB) > 0, e not a multiple of I(A:B). Name each region that separates A from B by its side containing A. Then three negative regions AZ1, AZ2, AZ3 have
> pairwise incomparable Z's.

Proof is complete with: Dilworth for width two, and "e = (e - (beta/2)I) + (beta/2)I, both valid, so an extreme e is a multiple of I(A:B)" (the cone is full-dimensional). Say "five OTHER terminals". Counts re-done with own code: 15 types of triples,
100 types of families of size >= 3, 112 types of crossing triples, 15 all separating, 97 with a non-separating member.

## Lemma F
Correct, with P and F including A, AT, the empty set and T as in section 1. Two fixes.
 1. "A small step works iff some change v has ..." should be "works IF". For a chosen H_i the converse is not shown (a step may lower S(AX_i) through another min cut of AX_i), and only "if" is used.
 2. Farkas gives sum over cuts y_U [xy in dU] = sum z_i [xy in dH_i] on edges with c(xy) > 0 (and <= where c = 0). To replace the left side by sum_Z |p_Z(x)-p_Z(y)| add: "two min cuts U, U' of the same AZ have no edge of positive weight
    between U-U' and U'-U, so all of them cross such an edge in the same direction."
EXACT check on the two printed graphs of lane 4 (t = 8, t = 10), where x = 0 is the largest: equality on 22 of 22 and 41 of 41 edges; all 12 and 18 level cuts of the p_k are min cuts.

## Programs (own code, hec6/referee_E/, integers; HiGHS only proposes c', which is rounded to rationals and re-checked over all cuts)
- `lems.py 4000 7` (lems_7.log). 4,000 random graphs, t = 3 to 5. Small changes with new vertices and subdivided edges: S(Y), S(AB) unchanged 4,000 of 4,000 (separating entropies moved in 3,993). Upward by up to 5 units: 4,000 of 4,000.
  Normal form (contracted, and also laid along cube paths): K still the smallest min cut, all claims on S hold, 7,099 of 7,099; Lemma S again there, 7,099 of 7,099.
  **Controls:** large decreases break it in 2,731 of 4,000; small decreases inside the LARGEST min cut in 302 of 369.
- `step.py 300 11` (step_11.log). 300 random (graph, P, F with two maximal chains), iterated: 1,044 steps, LP solvable and all rows of R_(x+dg') exact in every one, d from Lemma S's margin. **Control:** d = 1 breaks S(Y) in 905 of 1,044.
  130 of 300 runs reach x = g; the other 170 stop at my cap (8 steps, 64-bit numbers), no failure. Weak as a test of "two chains": random graphs never fail.
- `ctl.py 30` (ctl.log), the test with power, on the printed graphs. **Control, three incomparable negatives (t = 10):** e is valid by (H), checked exactly, e(S) = 0, I = 2, so any step of any size would give e < 0: impossible. Same for four at t = 8, where the LP is
  infeasible too. On that same t = 8 graph all 6 pairs of its negatives (with the empty set and T) are solvable and the small step is exact, d = 1 breaks S(Y) in all 6. All 4 triples are solvable on it too, so there it takes four.
- `types.py` (counts), `lemF.py` (Lemma F). Run from inside the folder with python3; each under 30 s.
- Run note: a first `step.py 1500 5` finished clean, but its log was overwritten by a rerun with one more assertion, which the governor killed at 16:19:31 (swap). I made the job smaller (300) and count only that.

Not reviewed: section 3 and later of QG1_LANE7.md, the paragraph "Check with what was known", the author's own test numbers. CLAIM(5) stays open.
