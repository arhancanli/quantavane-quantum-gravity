# The decision method for "is this entropy vector realisable?": theorem, proof, code check   (Tue 22 Dec 2026)

Labels: PROVED = full proof here, not yet refereed. EXACT = integer check by program. NUMERICAL = floating point. READ = taken from the paper, place given.

## 0. Answers to the five claims of the brief
1. Labels: correct, PROVED (Theorem A). There is no matching rule for intersections (Example 1).
2. Edges only between labels with nothing strictly between: correct, PROVED (Theorem B).
3. One finite linear program: correct, PROVED (Theorem B). CORRECTION: "infeasible gives a valid inequality violated by S" is
   true only for the complete label list. With labels thinned out by the saturations of S, the inequality read off the
   certificate holds on one face of the cone and is in general FALSE elsewhere (Theorem C; 4,372 catalogued rays break ours).
   S itself is still proved not realisable.
4. Column generation: no wrong verdict path found in the logic, one unchecked solver status, one incompleteness (section 5).
5. Tolerances: rule in section 6. Both test vectors now have EXACT integer certificates (section 7), including Ju-Czech row 1
   minus its Bell pair.

## 1. Definitions
Parties 0..N-1 and a purifier. R = the nonempty subsets of {0..N-1}. A graph has vertices V, weights w >= 0, and boundary vertices
coloured by the N+1 parties. A J-cut is a vertex set whose boundary vertices are exactly those with colour in J. w(X) = total weight
between X and V-X. S_J = the smallest w(X) over J-cuts X; S_empty = 0. H_N = all such S (the holographic entropy cone).
Sat(S) = the pairs (J,K), neither containing the other, with S_J + S_K = S_{J|K} + S_{J&K}.
A label is a 0/1 vector x = (x_J), J in R. Lab(S) = all labels with
 (L1) x_J <= x_K if J is inside K;  (L2) not x_J = x_K = 1 if J, K are disjoint;  (L3) x_{J|K} = max(x_J, x_K) for (J,K) in Sat(S).
Lab_N = all labels with (L1), (L2) only. Label of party i: x_J = 1 iff i in J. Label of the purifier: 0. These N+1 labels are distinct
and satisfy (L1)-(L3), so they lie in Lab(S) for every S.

## 2. Theorem A (labels). PROVED
**Theorem A.** If S is in H_N, then S is realised by a graph with vertex set Lab(S), each party sitting at its own label, such that for every J
the set C_J = {x : x_J = 1} is a minimum J-cut.
**Proof.** Take a graph realising S.
(a) If X, Y are minimum J-cuts, X&Y and X|Y are J-cuts and w(X) + w(Y) >= w(X&Y) + w(X|Y), so both are minimum. Hence there is a smallest
minimum J-cut W_J (the intersection of all). Put W_empty = empty.
(b) J inside K: W_J & W_K is a J-cut, W_J | W_K a K-cut, so S_J + S_K >= w(&) + w(|) >= S_J + S_K. So W_J & W_K is a minimum J-cut, and W_J is inside W_K.
(c) J, K disjoint: w(X) + w(Y) >= w(X-Y) + w(Y-X) with X = W_J, Y = W_K. X-Y is a J-cut and Y-X a K-cut, so X-Y is a minimum J-cut and contains W_J. So W_J & W_K is empty.
(d) (J,K) in Sat(S): S_J + S_K = w(W_J) + w(W_K) >= w(W_J | W_K) + w(W_J & W_K) >= S_{J|K} + S_{J&K} = S_J + S_K. So W_J | W_K is a minimum cut of J|K and
contains W_{J|K}. The other inclusion is (b).
Give v the label x(v)_J = 1 iff v in W_J. By (b),(c),(d) it lies in Lab(S); a boundary vertex of party i gets the label of party i.
Merge vertices with equal labels, adding parallel weights, and add the unused labels as isolated vertices. Every cut of the new graph
is a cut of the old one with the same weight, so no minimum drops; W_J is a union of label classes and becomes C_J with weight S_J. QED
**Example 1 (no rule for intersections).** Star with legs a=3, b=c=p=1 (p purifier), centre v. S_ab = S_ac = 2 with v inside, S_abc = 1, S_a = 3 with v
outside the smallest minimum cut. S_ab + S_ac = 4 = S_abc + S_a, yet x_ab(v) = x_ac(v) = 1 and x_a(v) = 0.
**Choice of purifier.** Any party can play the purifier (S_J = S of the complement). Pairs that become weak monotonicity,
S_J + S_K = S_{J-K} + S_{K-J}, add nothing: they only give W_{J-K} & W_K = empty, which is (L2). So trying all N+1 choices and keeping the
shortest list, as the code does, is right and loses nothing.

**Theorem A' (more saturations). PROVED.** Let sum a_L S_L >= sum b_R S_R be valid with a contraction map f (0/1 valued, on the labels, weighted), and an
equality at S. Then in the merged graph of Theorem A (before subdividing) (i) x_R <= f_R(x) for every x that labels a vertex of the original graph, and (ii) every edge
xy of positive weight is tight: sum a_L |x_L - y_L| = sum b_R |f_R(x) - f_R(y)|.
Proof. sum a_L S_L = sum over edges of w(xy) sum a_L |x_L-y_L| >= sum over edges of w(xy) sum b_R |f_R(x)-f_R(y)| >= sum b_R S_R. Equality forces (ii), and
{f_R = 1} is a minimum R-cut, also in the original graph, so it contains W_R (smallest). QED Labels breaking (i) and edges breaking (ii) can be left out of LP(L):
subdividing a tight edge through a label strictly between gives two tight edges, by the triangle inequality.
For monogamy this gives: S_AB+S_BC+S_AC = S_A+S_B+S_C+S_ABC implies x_ABC = max(x_AB, x_BC, x_AC), plus an edge filter. EXACT test: 200 of 200 random
graphs obey both. Gain so far is small: row 1 minus Bell keeps 140 labels, edges 513 -> 392; one six-party target 5,048 -> 4,998 labels.

## 3. Theorem B (one linear program). PROVED
For a label set L containing the N+1 party labels let E(L) = pairs {x,y} with no z in L, z != x,y, satisfying z_J in {x_J, y_J} for all J. LP(L):
 w_e >= 0 for e in E(L);   (1) sum of w_xy over x_J != y_J is <= S_J, all J;   (2) w(U) >= S_J, all J and all J-cuts U inside L.
**Theorem B.** For every L with Lab(S) inside L: S is in H_N iff LP(L) is feasible. For ANY L containing the party labels, a feasible point of
LP(L) is a graph realising S.
**Proof.** A feasible point is a graph on L. By (2) its entropies are >= S_J; C_J is a J-cut and by (1) costs at most S_J. So they equal S_J. (The labels of
this graph need not be its own smallest minimum cuts; that is not used.) Conversely take the graph of Theorem A on L. If z lies strictly
between x and y, replace the edge xy of weight w by xz and zy of weight w. For each J exactly one of the two is cut by C_J if x_J != y_J, none otherwise, so
C_J keeps its cost. Any cut that separates x from y separates x from z or z from y, so no cut gets cheaper. Hamming distances drop strictly, so
this ends, with all edges in E(L). QED
Finite: (2) has finitely many rows; with one flow per J instead it has size polynomial in |L| and 2^N. |Lab_N| = 4, 12, 81, 2646, 1422564 for N = 2..6.

## 4. Theorem C (what "infeasible" proves). PROVED
**Certificate** for (S, L): integers a_J >= 0, and finitely many triples (J_c, U_c, b_c), U_c a J_c-cut inside L, b_c >= 0 integer, with
 (C1) sum_c b_c [U_c separates x, y] <= sum_J a_J |x_J - y_J| for all x, y in L;   (C2) sum_c b_c S_{J_c} > sum_J a_J S_J.
Write g_K = sum of b_c over J_c = K and e(S') = sum a_J S'_J - sum g_K S'_K. (C2) says e(S) < 0.
**Theorem C.** (i) LP(L) is infeasible iff a certificate exists (S rational). (ii) If L = Lab_N, then e >= 0 on all of H_N. (iii) If L = Lab(S), then e >= 0 for
every S' in H_N with Sat(S) inside Sat(S'), that is on the face F_S = H_N with q = 0, where q = sum over (J,K) in Sat(S) of
S_J + S_K - S_{J|K} - S_{J&K}. Outside F_S it can fail. (iv) For M large enough e + M q >= 0 on all of H_N, and (e + M q)(S) = e(S) < 0.
**Proof.** (i) Farkas: multipliers a for (1), b for (2); the column of w_xy gives (C1) on E(L), and (C1) on E(L) gives it for all pairs, since the right
side adds up along a chain of labels between x and y and the left side obeys the triangle inequality. Rational data give rational, hence integer,
multipliers. (ii),(iii) Let S' be such a vector. By Theorem A it has a graph on Lab(S'), which is inside L. Then sum g_K S'_K <= sum_c b_c w(U_c) = sum_xy w_xy sum_c b_c [U_c separates]
<= sum_xy w_xy sum a_J |x_J-y_J| = sum a_J S'_J. (iv) q >= 0 on H_N by strong subadditivity, so F_S is a face. H_N has finitely many extreme rays r (Bao et al.,
Prop. 7). If q(r) = 0 then e(r) >= 0 by (iii). Otherwise take M >= -e(r)/q(r). S has q(S) = 0. QED
So a "no" from the thinned list is a full proof that S is not realisable, and a new entropy inequality only after adding M q. No useful bound on M is
proved (it needs the extreme rays, or a second certificate on Lab_N).
**EXACT illustration** (method/meaning.py, our certificate for row 1 minus Bell, 1,239 saturated instances): of the 200,000 catalogued seven-party rays 4,372
have e < 0. Every one of them has q > 0, as (iii) demands; only one ray on the list has q = 0. M must be at least 519 in the units of that certificate.
Consequence for the lane: do NOT publish a raw certificate from a thinned list as an inequality.

## 5. Theorem D and the check of colgen.py / colgen2.py
**Theorem D. PROVED.** Let V be a set of labels with the party labels. (i) A feasible point of LP(V) realises S (Theorem B). (ii) Let (a, b, U) be a certificate for V
and z not in V. If some p in [0,1]^cuts has sum_c b_c |p_c - U_c(v)| <= sum_J a_J |z_J - v_J| for all v in V, then LP(V + z) is still infeasible. (iii) If p can be chosen for all
z in L at once, with the same bound also between two new labels, then LP(L) is infeasible.
Proof of (iii), which contains (ii): p_c(v) = U_c(v) on V. For t in [0,1) let U_c^t = {x : p_c(x) > t}, a J_c-cut. The average over t of [U_c^t separates x,y] is
|p_c(x) - p_c(y)|. Finitely many different U_c^t occur; they with weights b_c dt satisfy (C1) on L, and (C2) is unchanged. QED
The one-label test (ii) for every z separately does not check pairs of new labels, so "no label helps" is NOT a proof of infeasibility. (iii) is a single convex
program and would be.
| part | verdict |
|---|---|
| Pricing test (price) | Correct for (ii). The comment "z helps iff no p" is right only for the current dual solution: t > 0 kills that certificate, it does not promise progress. Never used for a verdict. |
| Verdict "not" | Returned only when no unused label is left, tested before pruning, and only if the list is complete. Sound up to section 6. |
| Partial lists (some_types) | ntypes_partial returns code 3 when the list is cut off; then complete = False and the answer is "partial", never "not". Correct. |
| Pruning | Drops labels the feasible point does not use. Harmless for "yes" and cannot create a "not". But above 45 labels it keeps removing labels, so the complete list is practically never in use at once: I expect colgen2 to end in "timeout" on true negatives with long lists (from reading the code, not measured). Incomplete, not wrong. |
| Cuts carried between rounds | Every kept cut stays a J-cut after adding or dropping labels, since the party labels never leave. Correct. |
| Purifier swap | Correct (Theorem A, last remark); my own version agrees. |
| ntypes.cpp | Correct; agrees with a second enumeration by a different algorithm (section 7). |
| Solver status | NEVER CHECKED in inout, colgen2, rt.lp. A solve that stops early reports an objective above the optimum, which could fake a "not". This is the one real hole; a certificate closes it. |
| "realisable" | Means up < 0.001, which is NUMERICAL. Only an exact graph counts. |
| exact39.check | Ignores its argument "target": it compares with the relabelled vector in the solution, and works for N = 6 only. Rechecked with my own relabelling against the original targets: 39 of 39 hold (EXACT). |
| Integer flows | Safe only while every S_J < 1000 (arc capacity 2e8 at scale 2e5). All lane inputs seen here are far below. |

## 6. When a floating-point "not" is safe
**Proposition E. PROVED.** Let a, b >= 0 be the numbers returned (as exact binary fractions), rho = the largest violation of (C1) over E(L), v = sum b_c S_{J_c} - sum a_J S_J.
If v > rho * sum_J S_J, then S is not realisable, and (a + rho, b) is a certificate. Proof: two different labels differ in at least one J, so raising every a_J by
rho raises the right side of (C1) by at least rho; (C2) loses rho * sum S_J. QED Rounding a up and b down to multiples of 1/Q never increases rho and costs at most
(sum_J S_J + sum_c S_{J_c})/Q more.
Use: the threshold 0.001 of inout/colgen2 is safe if HiGHS reports "optimal" (so primal and dual values agree), its dual error is at most 1e-7, and sum_J S_J < 10,000. rt.lp uses 0.0001: only for
sum_J S_J < 1,000. The code checks none of this, so: a "not" counts only with a certificate from make_cert.py. In the other direction no tolerance helps: a "yes" needs an exact graph.

## 7. Programs and exact results (hec6/method/)
- make_cert.py: complete label list, floating LP, rounding and repair as in Proposition E, integer certificate as JSON.
- verify_cert.py: standard library, integers only, shares no code with the solver. It relabels the target itself, lists Lab(S) itself (unit propagation, not the search
  in ntypes.cpp), checks every cut, (C1) on ALL pairs, and (C2).
| vector | labels | violation | regions left / cuts | verifier |
|---|---|---|---|---|
| GHZ on 4 parties inside N=6 | 11 | 4 > 3 | 3 / 4, this is monogamy | VALID |
| GHZ on 7 parties | 13 | 4 > 3 | 3 / 4, monogamy again | VALID |
| Ju-Czech catalogue row 1 minus its Bell pair, N=7 | 140 | 77811488 > 77719766 | 29 / 180 | VALID, all 9,730 pairs |
Row 1 took 42 s; LP value 0.0934, needed only > 3.4e-10. So their seven-party claim for this row is now confirmed by an EXACT certificate, no longer a floating-point no.
- test_theorem.py (EXACT, 150 random graphs, N = 2..5, 128 with saturations): labels allowed 150/150, same entropies after merging and subdividing 150/150, the two label enumerations
  agree 150/150; label counts without saturation 4, 12, 81, 2646.
- test_decide.py: the whole method against the completely known cones N = 4 and N = 5 (372 facets).
  UNFINISHED. An early N = 4 run (seed 1) reached 40 vectors with a verdict: all 40 lie inside the cone, and inout and colgen2 both said yes with an exact graph 40 of 40.
  That run held NO vector outside the cone, so it does not test the "no" side. The script was then extended with such vectors (GHZ mixtures; for N = 5 vertices of the SA+MMI cone
  that violate a genuinely five-party facet), but the governor paused that run at 13:59 (load 49) before it printed a result. The "no" side of the solver is so far checked only
  by the three certificates above. Tampered copies of the row 1 certificate (target, coefficient, cut, label list) are rejected by verify_cert.py, 4 of 4.
- RUNNING (paused by the governor; it resumes by itself when load < 36 and memory allows): PID 55754, child 55758, started 13:58. In order: test_decide.py 5 1 60 150 -> decide5.log;
  test_decide.py 4 1 100 81 -> decide4.log; row1_nice.py 420 (small-integer certificate for row 1) -> row1_nice.log. Finished = a DONE line. An empty log is NOT a verdict. Until it starts,
  decide4.log still shows the last line of the earlier run that I stopped.

## 8. What is new, against the papers (READ, 22 Dec)
What was actually read: Bao et al. section 3.4 in full; Avis and Hernandez-Cuenca sections 2.1, 5 and the start of 3.1; 2612.19239 sections 6, 7 and the start of 8, 9; 2512.24490 introduction and theorem
statements; 2512.18702 abstract and the passages on minimum cuts and unrealisability; 2204.00075 Lemma 9 and introduction. The rest was searched by keyword only.
- **Merging by minimum-cut pattern: known.** Bao et al. 2015 (1505.07839), Lemma 6: every vector lives on the graph with vertex set {0,1}^(2^N - 1), party i at x_I = [i in I].
- **(L1), (L2), smallest minimum cuts, the count 1,422,564: known.** Avis and Hernandez-Cuenca (2102.07535), Theorem 1 and Corollary 1 with (2.13).
- **One LP for a fixed S: not written down in the papers read, but a short corollary** of Bao Lemma 6, because on that graph the cut {x_I = 1} is already known to be minimal. Avis and
  Hernandez-Cuenca test a fixed S with a mixed integer program on K_N (section 5, Prop. 9), where the binaries choose the minimum cut. The labels make them unnecessary. We should say "observation", not "theorem of ours".
- **The dual side: known.** 2612.19239 (Grimaldi, Headrick, Hubeny, Shteyner): Theorems 2 and 3, an inequality is valid iff it has a real contraction map, a convex program; its dual (45) is a graph
  on the same cube with the same cuts C_n. Our certificate on Lab_N is exactly such a map (Theorem D (iii) is their level-set argument), and Theorem 4 there is the restriction to (L1), (L2). They fix the inequality and
  search for a graph; we fix S and search for either. Their (36)-(37), neighbours only, is Theorem B's edge reduction on the full cube.
- **(L3), labels thinned by the saturations of S: not found** in the parts read of these five papers and of 2204.00075, or in one web search. Nearest: 2204.00075 Lemma 9 (vanishing mutual information iff minimum cuts split without edges between, i.e. the disjoint
  case) and its footnote 4, which sets saturated strong subadditivity aside. The proof is the standard uncrossing argument, so it is a useful observation, not a deep one. The same holds for Theorem A' (tight edges), Theorem C (iii)-(iv) and Proposition E.
- **2512.18702 and 2512.24490** (Hubeny, Rota): a different problem. They give an algorithm and prove that S satisfying SA and SSA has a simple forest graph iff the line graph of its correlation hypergraph is chordal. No LP, no verdict for
  graphs with loops; 2512.18702 names detecting unrealisability without known inequalities as an aim and takes first steps. Our method answers that for a given S and any graph, by computation, not by a criterion.
- Limits: the searched list is short (five papers, 2204.00075, keyword search in eight more local copies, one web search). 2412.18018 was not read.
**Safe wording:** "a practical exact decision procedure for a single entropy vector, built from known reductions plus a saturation-based reduction of the vertex set; both answers come with an integer certificate."

## 9. Next
0. Read decide5.log and decide4.log when they show DONE: every WRONG counter must be 0 and "outside" must be > 0, otherwise the test says nothing.
1. Fresh referee on sections 2-6 (short) and on verify_cert.py.
2. Every "not" in the lane through make_cert.py; every "yes" through an exact graph check against the original target.
3. For large lists: Theorem D (iii) as the stopping rule, so that colgen2 can also say "not" without loading every label.
4. To turn row 1's certificate into a global inequality: find M, or rerun with a label list closed under fewer saturations.
