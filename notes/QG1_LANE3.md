# QG1 lane 3: CLAIM(5) without counting regions   (started Tue 22 Dec 2026, 13:40)

Labels: PROVED = full proof below, NOT yet refereed. HAND = sketch. NUMERICAL = search or floating point. No odds.
Result: CLAIM(5) is still OPEN. New: Theorem B (no condition on the number of regions or terminals), inequality (*), two further local
moves, and a sharper missing lemma. No counterexample.

## 0. Intuition
Look at the graph, not at the inequality. K = smallest min cut of AB, I = G[K - {A,B}] ("the inside of the wedge"). Taking g units of A-B path out
of K fails only at inner edges that some tight cut crosses backwards. Each vertex of I can pay for one backward edge. So extraction can fail only if
some component of I has more edges than vertices, that is two loops. This does not mention regions at all. The Ju-Czech graph has exactly two
loops (10 inner edges, 9 inner vertices), and its deficit is exactly 10 - 9 = 1 = g. So the count is sharp.

## 1. Theorem B = THEOREM W (PROVED; referee 22 Dec 15:1x, INTERNAL_CHECK_W.md: correct, wording fixes F1-F7 applied below)
**Theorem B.** G a finite graph, terminals A, B and any set T. 2g = I(A:B). K a min cut of AB (K contains A, B and no other terminal). If every connected component of
I = G[K - {A,B}] has at most as many edges as vertices (cyclomatic number at most 1; I taken with its positive edges, loops deleted,
parallel edges merged; terminals are all parties including the purifier, one vertex each), then S - g b_AB is realised by G itself with some weights inside K
lowered. All regions, any number of terminals.
**Corollary B1.** Let l = the smallest number of edges whose removal leaves at most one loop in every component of I, and m = the largest weight of an edge of I. Then at least
g - l*m units can be extracted. (Ju-Czech: l = 1, m = 1, g = 1, so the bound is 0, and nothing can be extracted.)
**Corollary B2.** If a graph with I(A:B) > 0 saturates a valid inequality e >= 0 with e(b_AB) > 0, then for every min cut K of AB some component of I has
at least two loops. (Ju-Czech's
tree theorem says "at least one loop in G"; their example has exactly two in I.)

**Proof.** *Set-up.* Let c' range over weights with 0 <= c' <= c, c' = c off the edges inside K, such that c' realises S - x b_AB for some x in [0,g]. This set is compact, so
there is a largest x. Suppose x < g; replace c by that c', g by g - x > 0, and K by the smallest min cut of AB for the new weights. |dK| has not
changed, so K was still a min cut of AB and the new K lies inside it: I only loses vertices and edges, so it still has at most one loop per component.
We find a further extraction by some d > 0. The new weights realise S - (x+d) b_AB, and x+d <= g because I(A:B) >= 0 for them. This contradicts the choice of x.
*Step 1, regions that do not separate A from B.* Write w(M) for the weight from M to V - K. K is the SMALLEST min cut, so c(M, K-M) > w(M) for every nonempty M in
K - {A,B}. Lower the weights inside K by a small amount: this stays true, so |d(K-M)| >= |dK| for all M. For a cut V of AB, submodularity with K gives
|dV| >= |d(V&K)| + |d(V|K)| - |dK|, and V|K has no edge inside K on its boundary; so S(AB) is unchanged. For a cut W of Y in T, submodularity with the complement of K gives
|dW| >= |d(W-K)| + |d(K-W)| - |dK| >= |d(W-K)|, and W-K has no edge inside K on its boundary; so S(Y) is unchanged.
*Step 2, blocked edges.* Cuts of regions AX contain A and not B. For a positive edge xy inside K call the step x -> y allowed if no tight cut C of any AX has y in C and x not in C.
If an A-B path has only allowed steps, every tight cut crosses it exactly once; moving a small d from the path to nothing lowers every S(AX) by exactly d, and we are
done. Otherwise let R be the set of vertices of K that can be reached from A by allowed steps. A in R, B not in R. Every edge xy with x in R, y in K-R is blocked: some
tight C has y in C, x not in C. So x is not A and y is not B. Let D be the set of these edges, all inside I.
*Step 3, inequality (\*).* Let N run over the components of G[R-A] and of G[K-R-B]. For each N choose ANY tight cut C_N (of some AX). Let rev(N) = weight of the edges xy in D (x in R,
y not in R) with an end in N and x not in C_N, y in C_N. Then
   (\*)   g <= c(D) - sum_N rev(N).
Proof of (\*). For N in R put M_N = N - C_N, otherwise M_N = N & C_N. For N in R: C_N | M_N is a cut of the same region, so M_N has at least as much weight to the rest of the graph outside C_N as to C_N, hence
w(M_N) >= c(M_N, C_N & K) - c(M_N, K-C_N-M_N). The neighbours of M_N in K are A and N - M_N, both in C_N, and ends of D-edges. (B is no neighbour, other components are not either.)
So w(M_N) >= c(M_N, A) + c(M_N, N-M_N) + sum over D-edges xy at M_N of (+c if y in C_N, -c if not). The mirror image holds for N in K-R with B in place of A.
Let M = union of the M_N, P = R - M, Q = K - R - M. P contains A, Q contains B, no other terminal, so
S(A)+S(B) <= |dP| + |dQ| = w(K) - w(M) + c(M, P|Q) + 2c(P,Q), and w(K) = S(AB). So 2g <= c(M,P|Q) + 2c(P,Q) - w(M). Insert the bounds on w(M). Everything
except D-edges cancels. A D-edge with 0, 1, 2 ends in M needs 2, 1, 0 and receives the signs of its ends in M; in each case need - received = 2 - 2(number of ends
counted in rev). Summing gives (\*). 
*Step 4.* Contract each N to a point. D becomes the edge set of a graph on the N's in which, again, no component has more edges than vertices (contracting a connected set does not
raise edges - vertices). So the edges of D can be assigned to pairwise different N's, each to one of its two ends (tree: child of the edge; one loop: go round it). For N with
assigned edge f take for C_N a tight cut that blocks f: rev(N) >= c(f). So sum rev(N) >= c(D) and g <= 0. Contradiction. QED
*Corollary B1:* same proof at the largest x. Contracting the N's does not raise edges - vertices in any component, so at most l edges of D stay unassigned, each of weight
at most m. So sum rev(N) >= c(D) - l*m, and what is left satisfies g - x <= l*m. QED
*Corollary B2:* if I had at most one loop per component, S - g b_AB would be realisable with value -g e(b_AB) < 0 on e. QED
(\*) holds for EVERY set R in K with A in R, B not in R, A not adjacent to K-R and B not adjacent to R; blocking is used only in Step 4.

**Test (exact integers; hec6/lane3/thmB_check.py, all cuts enumerated).** 3,309 random graphs with g > 0 and at most one loop per component (3 to 5 other terminals): all 3,309 extracted, every
region checked by an LP over all cuts. (\*): 28,962 random choices of cuts, 0 violations. Ju-Czech graph: 2 loops, g = 1, not extracted, as it must be.

## 2. Three region-free moves (PROVED, one table each; the 16 states are checked in hec6/lane3/moves_check.py)
Let u, u' be vertices joined to A and v, v' joined to B, all in the smallest K. State of a cut: which of them lie on A's side.
**Move H0.** One u and one v. If no tight AX-cut has u on A's side and v off it, extract d: lower Au and vB by d, raise uv by d (uv need not be an edge before).
The change is d(-[u off] - [v on] + [u, v on different sides]) = -d unless u is on and v is off.
**Move H1 (4-cycle).** Edges uv, uv', u'v, u'v' positive. If no tight AX-cut crosses two of these edges backwards, then a Bell part can be extracted: lower the four edges by d and the
edges Au, Au', vB, v'B by d, and add a new vertex h joined to u, u', v, v' by weight d. With a = #{u,u' off A's side}, b = #{v,v' on A's side} the change is
d(-2 + 2 min(a,b) - 2ab) = -2d unless ab >= 2.
**Move H2 (path u'-v-u-v').** Edges u'v, uv, uv' positive. If no tight AX-cut crosses two of them backwards and none has u, v' on A's side and u', v off it, then extract d: lower the three
edges, Au and vB by d, and add h joined to all four by d. The change is d(-1 + 2(min(a,b) - r)), r = number of backward edges.
**General star move** [corrected by the referee]. H a connected graph on p u's and q v's in which EVERY edge joins a u to a v (a subgraph is enough; false with a triangle), e > max(p,q) edges, each of weight >= d, every x in H with weight >= deg_H(x)-1 to A or B. Lower the edges inside H by d and those weights by (deg_H(x)-1)d,
join a new vertex h to H by d and to A (if q > p) or B (if p > q) by |p-q|d. The change is d(-(e - max(p,q)) + 2(min(a,b) - r)): extraction of (e - max(p,q))d if no tight cut has r different
from min(a,b). H1 and H2 are the cases e = 4 and e = 3 with p = q = 2.
(Non-separating regions: put K' = K, or K with h added. S(Y), S(AB) do not fall: c(M, K'-M) > w(M) for all nonempty M in K' - {A,B} and small d (for M = {h},
w(M) = 0). They do not rise: if W is a tight cut of Y then W - K is also tight, by Step 1, and has no edge inside K' on its boundary; for AB use K' itself. u, u', v, v' are
four different vertices; in H2, u' and v' need not be joined to A or B. In H1, H2 the new vertex h joins K; pulling it out never helps because all inequalities of Step 1 are strict.)
So if S admits no extraction, then in EVERY realisation: every inner edge leaving R is blocked; for every neighbour u of A and v of B some tight cut has u on A's side
and v off it; every such 4-cycle has a doubly reversed tight cut, and every such path has the tight cut named in H2 or a doubly
reversed one.

## 3. Balanced wedges: a formula (PROVED), and what it says about five
Class: I bipartite with unit edges, sides U (joined to A) and V (joined to B); a vertex x of inner degree d(x) has weight d(x)-1 to A or B and one unit leg to its own star, whose other
legs go to an odd set J(x) of terminals; K is a min cut of AB. Ju-Czech's graph is in this class: I is the theta graph with paths of 2, 4, 4 edges.
Put o_x(X) = 1 if X contains more than half of J(x). W_X = {u in U: o_u = 0} | {v in V: o_v = 1}. nu = matching number. Then
   S(AX) = |E(I)| + const_X - |W_X| + 2 nu(I[W_X]),    g = |E(I)| - |V(I)|,
where const_X is the cost of the outer stars alone.
Proof. For one edge [u and v on different sides] + [u off A's side] + [v on A's side] = 1 + 2[edge backwards]. Sum over edges, take the d(x)-1 fields and the star legs into account:
cost = |E| + const_X - |W_X| + 2(#backward edges + #vertices of W_X on the wrong side). The minimum of the bracket is the smallest vertex cover of I[W_X], which is nu by Koenig. QED
By H1 a balanced wedge that admits no extraction has no 4-cycle (at most one backward edge per vertex can be tight there). With Theorem B: two loops and no 4-cycle, so
at least EIGHT inner vertices; the smallest shapes are theta(3,3,3) with 8 and theta(2,4,4) with 9, the latter being Ju-Czech's.
(Take K smallest here; the fields Au, vB used by H1 are at least 1 because the vertices of a 4-cycle have inner degree at least 2.)

## 4. Where five has to enter (honest negative, 22 Dec 14:4x)
Sections 1 and 2 hold for every number of terminals, so by themselves they cannot prove CLAIM(5). What was checked:
- Exact counts (hec6/lane3/loops*.cpp, integers). Balanced wedges whose every inner edge is blocked and to which no H0, H1, H2 or larger one-vertex star move applies exist at t = 4, 5 and 6.
  With single-terminal labels: theta(3,3,3) 6, 56, 130 label classes; theta(2,4,4) 0, 219, 738. With odd stars at t = 4: 1,288 and 1,204. CLAIM(4) is true, so
  these t = 4 cases are NOT obstructions: single moves inside K are too weak, combinations are needed.
- NUMERICAL: for single-terminal labels, combinations of moves on the graph's own vertices do extract g: t = 4 theta(3,3,3) 3 of 3 different graphs; t = 5 theta(3,3,3) 38 of 38 (integer re-check of
  all cuts, ownex.py); t = 5 theta(2,4,4) 172 of 172 (floating point, ownlab.py; the integer re-check was killed by the governor).
  At t = 6 the same class gave no confirmed failure either (two apparent ones vanished with another choice of min cuts), so this class does NOT separate 5 from 6.
  What Ju-Czech's graph has and this class lacks is the two outer stars on three terminals each (labels "at least 2 of 3").
- Self-dual monotone functions, the possible labels of a private outer piece: 81 on five terminals, 2,646 on six [last number from the literature; 81 counted here, covers.cpp].
- Ju-Czech's graph with C made an inner vertex (t = 5, mv.py, own vertices, floating point): the cheapest extraction found is not a path. It lowers A-u1, A-u2, A-u4, B-v13, B-v14, B-v23, B-v24, u3-v13,
  u3-v23, u4-v14, u4-v24, u4-C by 1/3 and raises u1-u2 and B-C by 1/3. It joins B to the vertex C that lies OUTSIDE K. That is impossible to copy when C is a
  terminal. With O or D made inner instead, plain paths A-u-v-B suffice.
HAND conclusion: five enters through outer vertices that are not terminals. Any proof that changes only the inside of K has to use the labels of the outer vertices.

## 5. The sharpest missing lemma
**Lemma P5 (open).** |T| = 5, g > 0. If S admits no extraction, then S has a realisation with l*m < g (l, m as in B1), or one to which a path, H0, H1 or H2 applies.
P5 implies CLAIM(5): take the largest extraction x of S (it exists: the realisable vectors form a closed cone); if x < g then S - x b_AB admits no extraction and has I(A:B) = 2(g-x) > 0, and P5 together with
B1, H0-H2 extracts more. It is logically equivalent to CLAIM(5), but asks for less to be BUILT: not the vector S' for all 32 regions, only another realisation of the
same S whose inside passes an explicit threshold. Ju-Czech's graph sits exactly ON the threshold (l*m = 1 = g), so at t = 5 any strict gain is enough.
**Lemma Q5 (open, strictly weaker than CLAIM(5)).** Every balanced wedge (section 3) with |T| = 5 and exactly two loops admits an extraction. It is a special case of CLAIM(5); its six-terminal
version is false (Ju-Czech's graph is one of its members); and by sections 1-3 it starts at 8 inner vertices. It is the smallest class known here that contains the known failure.
Finite list for its first shape, theta(3,3,3), odd stars, up to renaming terminals: 37,208,717 label classes, 907,652 with every edge blocked, 694,600 after H0, H1, H2 and all
one-vertex star moves. Each needs one linear program over vertex types. theta(2,4,4) has 5 * 10^8 classes and was only sampled. Longer paths are NOT bounded: a bound on the path length is missing.
General frame (exact counts): the inside of K needs at most 7,579 inner vertices, the monotone functions of 5 variables other than the constants, joined along 35,512 cover edges
(paper bound by merging equal labels; 168 and 454 for four terminals).

## 6. Warnings for the other lanes
- hec6/colgen2.py can answer "realisable" wrongly: on four K_{2,3} vectors (lane3/k23.py) it returned "realisable, 7 vertices, 1 round", its own exact check failed, and a separate LP shows those vectors
  are not sums of Bell pairs. Count a colgen2 answer only with the exact check (as was done for the 39 and for the merges). I did not find the cause.
- bellx.reweight and my ownex.py fix ONE min cut per region. A "no" can depend on that choice: two six-terminal cases changed to "yes" with another choice. A "no" from them is not "own
  vertices are not enough" unless several choices agree.
- Small five-terminal example where new vertices seem necessary (6 choices of cuts agree): I = K_{2,3}, A-u weight 3, v-B weight 2, inner edges 1, one private terminal of weight 1 on each of the five inner vertices,
  g = 3.5. Realisable with 23 vertex types (rt.py, floating point). H1 is the move that brings in the new vertex.
- No result: all-type decisions for the irreducible t = 5 candidates and the Ju-Czech control for that pipeline. The governor paused or killed them (14:02, 14:18, 14:25, 14:27, 14:28). The control never ran, so nothing is claimed.

## 7. Next attacks, in order
1. Referee Theorem B and (\*) (section 1; one page, no code needed).
2. Q5: run lane3/dechits.py on a machine with free memory, control first:
   `cd hec6 && python3 lane3/jcctl.py` (must say "not"), then `... lane3/dechits.py 5 theta333 600 1500 0` and `... 5 theta244 600 1500 0`.
   A "not" at t = 5 refutes CLAIM(5). None is evidence for Q5 only if the six-terminal control finds failures.
3. Outer moves: extend H0-H2 to vertices outside K (join B to an outer vertex, as in section 4) and prove them region-free. This is where five can enter.
4. Inequality (\*) in label form: with all edges cut into single label flips, rev(N) is the largest weight of one region among the D-edges at N, so a graph without extraction needs inner pieces N whose
   D-edges use at least three regions in balance (HAND). Combine with 5 terminals.
