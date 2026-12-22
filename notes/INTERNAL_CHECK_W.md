> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Referee report on Theorem W (called "Theorem B" in QG1_LANE3.md, sections 0 to 2)   (Tue 22 Dec 2026, 15:0x)

I read LANE_RULES.md, QG1_LANE3.md sections 0 to 2, STATE_QG1.md, and arXiv 2611.21726 (main text and Supplement A). I did not open
hec6/lane3. The proof was checked by hand. The program is my own, written from the statement: hec6/referee_w/ref_w.py, exact integers.

| Statement | Verdict |
|---|---|
| Theorem W | ACCEPT WITH FIXES (wording only, F1 to F3; no step is broken) |
| Inequality (*) | ACCEPT |
| Corollary B1 | ACCEPT |
| Corollary B2 | ACCEPT WITH FIXES (F4, wording) |
| Move H0 | ACCEPT WITH FIXES (F5: one missing line about non-separating regions) |
| Moves H1, H2 | ACCEPT WITH FIXES (F5; F6: vertices distinct) |
| General star move | ACCEPT WITH FIXES (F7: false as written when H has a u-u or v-v edge; true for bipartite H) |
| "Contains Ju and Czech's tree theorem" | ACCEPT (F4 says which graph "loop" refers to) |
| "Their graph has exactly two loops in I" | ACCEPT (exact check) |

## Theorem W, step by step
- **Largest x, new K.** The admissible (c', x) form a nonempty compact set, since x = S(A) - S'(A) is continuous. dK has no edge inside K and
  S'(AB) = S(AB), so K is still a min cut and the smallest min cut K1 lies in K. A subgraph of a graph with at most one loop per component has
  the same property. Edges inside K1 are inside K, so a further step stays admissible. The new x stays <= g because I(A:B) >= 0 (F1).
- **Step 1.** Up to complement every non-separating region is some Y in T, and AB is the case Y = T. For M nonempty in K - {A,B},
  c(M, K-M) - w(M) = |d(K-M)| - |dK| > 0 because K is the smallest min cut. There are finitely many M, so this survives a small change.
  Both submodular inequalities are used in the right direction. S(Y) and S(AB) do not move.
- **Exact change of S(AX).** Every tight cut crosses an allowed path once and drops by d. A cut that is not tight drops by at most (length of path)*d,
  which is less than its slack + d for small d. So all S(AX) drop by exactly d, however many cuts are tight or nearly tight.
- **R and D.** A blocked step x -> y has a tight C with y in C, x not in C. So x is not A and y is not B; and x is not B, y is not A, because A is in R and B is
  not. Hence D lies in I, A has no positive edge to K-R and B none to R. An edge AB inside K is itself an allowed path.
- **(\*).** K holds no other terminal, so C_N | M_N (N in R) and C_N - M_N (N in K-R) are cuts of the same region. I rederived both bounds
  on w(M_N), including the parts outside K that are dropped (they have the right sign). An end in M of a D-edge has sign + exactly when
  C_N reverses the edge, and an end of a reversed edge is always in M. Need minus received is 2 - 2(reversed ends) for 0, 1 and 2 ends in M.
  (\*) needs only: K a min cut of AB, A in R, B not in R, no A-(K-R) edge, no B-R edge.
- **Step 4.** Contracting a connected N removes |N|-1 vertices and at least |N|-1 edges. Parallel D-edges stay separate; D has no loops, since
  its two ends lie in different N. So each component of the quotient has edges <= vertices, and its edges go to different end-vertices.
  Each N gets at most one edge f and one tight cut blocking f, so rev(N) >= c(f). The sum gives g <= 0. Correct.
- **Parallel edges, loops, zero weights.** Harmless, and the hypothesis can be weakened (F2).

## Corollaries
- **B1.** l equals the sum over components of max(0, edges - vertices). (After removing F, edges - |F| <= vertices in each component; conversely
  keep a spanning tree plus one edge.) This number does not grow for subgraphs or under contraction, and lowered weights stay <= m. So at the
  largest x, at most l edges of D are unassigned and g - x <= l*m. "m = largest weight" is needed: the unassigned edges need not be the l edges
  that were chosen in I.
- **B2.** Correct for every min cut K of AB, not only the smallest, and for every valid inequality e, not only facets.

## Fixes (corrected text)
- **F1** (end of Step 2): "The new weights realise S - (x+d) b_AB, and x+d <= g because I(A:B) >= 0 for them. This contradicts the choice of x."
- **F2** (statement): "I is taken with its positive edges only, loops deleted and parallel edges merged." (The proof covers this; the count is then smallest.)
- **F3** (set-up): "one loop" means cyclomatic number at most 1 in each component. Terminals are all parties including the purifier; external vertices of
  one party are glued to one vertex.
- **F4** (B2): "If a graph with I(A:B) > 0 saturates a valid inequality e >= 0 with e(b_AB) > 0, then for every min cut K of AB some component of I
  has at least two loops. (Ju and Czech: at least one loop in the graph BEFORE external vertices of one party are glued. Their Figure 1 has cyclomatic
  number 2 before gluing, and exactly 2 in I.)" "Other than subadditivity" can go: I(A:B) >= 0 is not saturated.
- **F5** (after the moves): Step 1 as written only covers lowered weights, but the moves raise uv and add h. Put K' = K, or K | {h}. Add: "S(Y), S(AB) do not
  fall: c(M, K'-M) > w(M) for all nonempty M in K' - {A,B} and small d (for M = {h}, w(M) = 0). They do not rise: if W is a tight cut of Y then W - K is
  also tight, by Step 1, and has no edge inside K' on its boundary; for AB use K' itself."
- **F6**: u, u', v, v' are four different vertices. In H2, u' and v' need not be joined to A or B.
- **F7** (star move): "H a connected graph on p u's and q v's in which EVERY edge joins a u to a v (a subgraph is enough), e edges, e > max(p,q). Weights: every u has
  weight >= (deg_H(u)-1)d to A, every v >= (deg_H(v)-1)d to B, every edge of H >= d." Without this it is false: H = triangle u1 u2 v (p = 2, q = 1, e = 3).
  With all three on A's side the true change is 0 and the formula gives -d.
- Last paragraph of section 2: "every inner edge leaving R is blocked" holds by definition. The content is "B is not in R".

## The tree theorem
Supplement A: T a finite weighted tree, A and B may each have many external vertices, 2 gamma = I(A:B) > 0; then S(T) - gamma b_AB is realised by a forest.
Glue the external vertices of each party. Then I = G[K - {A,B}] is a subgraph of T, so a forest, and Theorem W applies. The new graph is T with
some weights lowered, so it is again a forest. This is their statement, with the same graph.

## Exact checks (hec6/referee_w/ref_w.py; all cuts enumerated; logs in the same folder)
- **The theorem.** 48,782 random graphs with g > 0 and at most one loop per component (18,406 of them glued trees): all 48,782 fully extracted, all regions
  exact, no weight raised, nothing changed outside K. On 1,442 of them every region was recomputed by a separate max-flow routine. 8,868 of the
  graphs are mutants of the Ju-Czech graph or balanced wedges; in 6,384 of these some inner edge was blocked in both directions.
- **Failure with two loops.** Ju-Czech graph: G7 in hec6/bellx.py has the same edges as my list. I took the shape (octagon, diameter, two arms) from the
  line coordinates of Figure 1; which external label sits where I did not read off independently, but the saturation of (14) below supports it.
  2g = 2, one min cut of AB, I has 9 vertices, 10 edges, one component, two loops. No allowed A-B path; the program stops with g = 1 left. That nothing
  can be extracted in ANY graph follows from their inequality (14): exact value 0 on S and 2 on the Bell pair, and I checked all 16 rows of their
  contraction map. With D = 10 edges the best value of (\*) is 10 - 9 = 1 = g.
- **Control hit rate.** On 9,417 near-failure graphs with two or more loops in a component the extraction stopped early 190 times, each time with exactly two
  loops in the worst component. On the 26,088 plain random graphs with two or more loops it never stopped, so those say nothing about sharpness.
  A stop means no allowed path is left; it is not a proof that no graph realises the target.
- **(\*)** 202,034 random choices of K, R and cuts: 0 violations, 6,823 equalities. With cuts that are not tight it is violated 19,540 times.
- **B1.** 0 violations on 35,505 graphs; in 108 the extraction stopped with exactly l*m left.
- **Moves.** All states of H0, H1, H2 agree with the text. Star move: every connected bipartite H with p, q <= 4 and pq <= 9, and a seventh of
  those with pq = 12 (pq = 16 not done): 88,516 states, 0 wrong. Applied to random graphs with the stated condition: H0 20,869, H1 3,724, H2 69,420 times, all regions exact, 0
  failures. The star move beyond H1, H2 was checked on the table only.
- The governor killed three runs for memory (319, 62, 68 MB). I made the job smaller each time; hard_21.log is such a partial run and is counted up to
  its last PROGRESS line.

Re-run, from hec6/referee_w: `PY ref_w.py moves`, `PY ref_w.py g7`, `PY ref_w.py random 55 11`, `PY ref_w.py hard 100 22`, `PY ref_w.py mgraph 40 3`.

## Limits
Theorem W does not decide CLAIM(5), and it does not use "five", as the author says. "Sharp" means: with two loops the statement is false for
some graph (six other terminals). It does not mean that every graph with two loops fails.
