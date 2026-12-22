# QG1 lane 1: proof attempt on CLAIM(5)   (Tue 22 Dec 2026, 12:06 - 12:52)

Labels: PROVED = full proof below, not yet refereed. HAND = sketch. NUMERICAL = floating-point LP only.
Result: CLAIM(5) is still OPEN. Theorem A below is a proved part. No counterexample was found.

## 0. Intuition
Remove A-B paths from the region K around AB. Every min cut of AX must lose exactly g. A path A-v-B is crossed once by every
cut that separates A from B, so it can always be removed. Trouble starts with A-u-v-B when some tight cut contains v but not u:
it crosses the path three times and loses 3 instead of 1. The damage can be shared between the two ends u and v, and each vertex
can absorb one unit of it. So the count that matters is (reverse pairs) against (vertices that can absorb them).

## 1. The hand reduction in STATE_QG1.md
- Two-star multiflow, the sandwich, and "0 <= f <= w is automatic": HOLD. Check of the last: mu({e}) = lam(A)+w(e)-2f(e) <=
  g_in({e}) <= lam(A)+w(e) gives f(e) >= 0; the mirror image gives f(e) <= w(e). Cuts with A, B on the same side are fine
  because max flow from AB saturates dK.
- CORRECTION: "star works <=> h <= mu <= g_in" is only "<=". The upper bound mu <= g_in is needed for routability, not for the
  replaced graph to have the right entropies (only the minimum over s must match).
- The same argument works with any K' in place of the star. (1)-(3) of section 2,
  with one label bit and one condition (3) per region, are sufficient (necessity is not shown).

## 2. Theorem A (PROVED; referee 22 Dec 13:17 ACCEPT WITH FIXES, all six fixes applied below, see INTERNAL_CHECK_THMA.md). Three separated left-hand regions are never enough. Any number t of other terminals.
**Theorem A.** Let G be a graph with terminals A, B, T, 2g = I(A:B), and X_1, X_2, X_3 subsets of T. There is a graph G' with
S'(AX_i) <= S(AX_i) - g (i=1,2,3); S'(AZ) >= S(AZ) - g for all Z in T; S'(Y) = S(Y) for all Y in T; S'(AB) = S(AB).
**Corollary.** Let e >= 0 be a valid inequality, written without B (purify), whose positive terms contain at most three distinct
regions of the form AX. Then e - (e(b_AB)/2) I(A:B) >= 0 is valid. Hence a facet with e(b_AB) > 0 other than subadditivity has at
least FOUR distinct positive regions separating A from B. Ju-Czech's (14) is a valid inequality with exactly four, and (14) - I(A:B)
fails on their graph. So four is sharp for Theorem A and for valid inequalities. It is not known to be sharp for facets: (14) is
not a facet ((14) - I(A:D) is valid), and their seven explicit facets have 8 to 10.
Proof of the corollary: positive separated terms satisfy S >= S'+g, negative ones S <= S'+g, the others are equal, so
e(S) >= e(S') + g e(b_AB) >= g e(b_AB).

**Proof of Theorem A.**
*Normal form.* K = smallest min cut of AB. U_i = a min cut of AX_i. Label v in K by x(v) = ([v in U_i])_i in the cube Q = {0,1}^3;
A = 111, B = 000. Merge equal labels and lay every edge inside K along a shortest cube path, using cube vertices. Merging and
subdividing never lower a min cut, and the cuts U_i and K keep their cost. So S~ >= S with equality on AX_i and AB, and g~ >= g.
Now K is a weight c on the 12 cube edges, with boundary weight w(x) at x. Boundary weights at A and B are constants and drop out;
write w(V) for the sum over inner x in V. H_i = {x_i = 1}. For U with A in U, B not in U put
f(U) = min over V (A in V, B not in V) of c(dV) + w(V sym.diff. U). By submodularity (W+K contains A, B and no other terminal) the min cuts of A and of B
in G~ can be taken inside K, so S~(A) = w(A)+f({A}), S~(B) = w(B)+f(Q-B), S~(AB) = w(A)+w(B)+w(inner), and
2g~ = f({A}) + f(Q-B) - w(inner). If fewer than three regions are given, repeat one.
*Enough:* find c' >= 0 on the cube edges with
 (1) c'(dU) >= f(U) - g~ for all such U;  (2) c'(dV) >= w(V) for all V of inner vertices;  (3) c'(dH_i) <= c(dH_i) - g~.
(1): take an AZ-cut (U, outside part O) of the new graph and let V attain f(U). The cut (V, O) of G~ costs at most f(U) + (boundary
edges cut by (U, O)) + (outside edges cut by O), and at least S~(AZ). Replacing f(U) by c'(dU) + g~ gives cost >= S~(AZ) - g~. (2): pulling V out of a cut of Y in T never costs more, so S'(Y) >= S(Y);
the old min cut of Y avoids K (if W is a min cut of Y then |d(W-K)|+|d(K-W)| <= |dW|+|dK|, and K-W contains A, B and no other
terminal, so |d(K-W)| >= |dK| and W-K is also a min cut), so S'(Y) <= S(Y). S'(AB) = S'(T) is the case Y = T. (3) gives AX_i. (1)-(3) are statements about the graph G'' with
weights c' inside K and the boundary and outside edges of G~. Finally add an A-B edge of weight g~ - g: it raises exactly the
cuts separating A from B, by g~ - g, and gives G'.
*Duality.* If (1)-(3) has no solution there are y_U, y0_V, z_i >= 0 with, for every cube edge of direction i,
 sum_U y_U [edge in dU] + sum_V y0_V [edge in dV] <= z_i, and
 sum y_U f(U) + sum y0_V w(V) + D g~ > sum z_i c(dH_i), where D = |z| - |y|. (D >= 0: follow a chain from A to B.)
We show the opposite inequality. Put r = D/2. Let Om be a non-atomic measure space of size |z|: a piece of size y_U labelled U
for each U, a piece of size r labelled {A}, a piece of size r labelled Q-B. P(x) = {om : x in U_om}; n(x) = sum of y0_V with x in V;
z(x) = sum of z_i over x_i = 1; d_x = |P(x)| - z(x); r_x = r - n(x).
 (a) Chains from B and from A give |d_x| <= r_x.
 (b) For x of level 1 below x' of level 2: 2|P(x)-P(x')| <= d_x - d_x' - |n(x)-n(x')|.
*Repair.* Halve each P(x)-P(x'): remove one half from P(x), add the other half to P(x'). Each x has exactly TWO neighbours x', and
each x' exactly TWO x. By (a),(b) the part removed at x has size R <= (d_x + r_x)/2 and the part added at x' has size
A' <= (r_x' - d_x')/2. Now Psi(x) is contained in Psi(x') for all pairs. Fix the sizes to exactly z(x), in this order:
 1. too large at level 1: remove anything; too small at level 2: add anything;
 2. too large at level 2: remove outside the two level-1 sets below (their union has size <= z(x'));
 3. too small at level 1: add from the intersection of the two sets above, of size >= z(x')+z(x'')-|z| = z(x).
The total change at x is at most max(|d_x|, 2R - d_x) <= r_x at level 1 and max(|d_x|, 2A' + d_x) <= r_x at level 2. With Psi(A) = Om,
Psi(B) = empty, every edge of direction i has |Psi(x) sym.diff. Psi(x')| = z_i exactly.
*Conclusion.* U'_om = {x : om in Psi(x)}. Integrate f(U_om) <= c(dU'_om) + w(U_om sym.diff. U'_om) over Om:
 sum y_U f(U) + r f({A}) + r f(Q-B) <= sum z_i c(dH_i) + r w(inner) - sum y0_V w(V). Since r(f(A)+f(Q-B)-w(inner)) = D g~, done. QED
Numerical check: 3,568 random three-cube instances with g > 0, all solvable (lane1/pm.py).

## 3. Why it breaks at four, and where 5 enters
Local problem on the m-cube: same as (1)-(3) with m halfspaces; W = set of labels with boundary weight. The proof used only that
each vertex of W meets at most two reverse pairs. In general each vertex of W can absorb total share 1 as lower end and 1 as upper
end, so a component of the pair graph on W is harmless when it has at most one cycle, and is in danger with two. Pairs that share an
intermediate label (4-cycles in the pair graph) pass through that label and do not count.
NUMERICAL test on the 4-cube, equal pair weights, small integer weights (lane1/pat.py, pat.log). Best gap/g:
| W | vertices | pairs | gap/g |
|---|---|---|---|
| all pairs + all triples (subdivided K4) | 10 | 12 | 0.2000 FAILS |
| one pair removed | 9 | 10 | 0.2500 FAILS |
| singles + pairs (mirror image) | 10 | 12 | 0.2000 FAILS |
| theta graph (paths 3,3,3) | 8 | 9 | 0.2857 FAILS |
| one triple removed (pairs = vertices) | 9 | 9 | 0 |
| two pairs removed (opposite; adjacent) | 8 | 8 | 0 |
| singles + triples (only 4-cycles) | 8 | 12 | 0 |
All eight agree with the rule. A zero means "no failure in 45-153 instances", not a proof. Random hill climbing missed even the
known failures, so a blind search that finds nothing says little.
Ju-Czech's graph is the first row: the positive regions are the four stars of K4 and the six other terminals are its six edges.
All four examples of theirs that were read, (14), (B1)-(B3), have this pattern.
WHERE 5 ENTERS (HAND, heuristic): a non-terminal boundary vertex that sees only two others can be moved freely (degree 3 can be
replaced by a triangle), so each one that hurts needs at least three terminals, and two of them share at most one. On 5 points there
are at most TWO triples pairwise sharing at most one point: 6 pairs, 7 vertices, no cycle. On 6 points there are FOUR: 12 pairs, 10
vertices, two or more cycles. This is the exact place where 5 and 6 differ. It is not a proof: see section 5.

## 4. Other numerical facts
- lane1/ineq.py tests by one small LP whether e minus its Bell part is valid. t=6 controls: (14),(B1),(B2),(B3) themselves valid, and
  all four violated after the subtraction. Emptying one of the six terminals gives 24 valid five-terminal inequalities: for 23
  the subtraction stays valid; (B3) with G emptied hit the iteration limit, UNDECIDED.
- INVALID TEST, do not reuse: the same script also identified two terminals in the inequality. That is not a valid operation on
  inequalities (it is one on graphs), so its 60 "VIOLATED" lines mean nothing.
- lane1/cegar.py decides S' by growing a list of upper-bounded regions. Ju-Czech at t=6: not realisable, gap/g 0.125, 5 regions, 32 vertex
  types, under a second. Ju-Czech with terminal C replaced by an inner vertex joined to D,E,F,G (t=5): realisable, 12 regions.
- 495 random weightings of that t=5 graph: no failure on the four K4 regions.
- 9,529 random t=5 graphs (7,974 with I > 0): none even fails own-vertex repair. The same generator also finds nothing at t=6, where
  failures exist, so this is NOT evidence. The pattern-guided hunt (hunt2.py) was paused by the governor twice and has no result.
- data/batch_1.log is finished: see the count in STATE_QG1.md; target 22 timed out and is undecided.
- CAUTION on old evidence: Ju-Czech prove that tree graphs always allow Bell extraction. If the 3.8 million catalogued rays are
  all realised by trees, that scan carries no information about CLAIM(5). Check before quoting it.

## 5. What is missing (one lemma, two parts; neither is proved)
**Lemma M.** Let |T| = 5, I(A:B) = 2g > 0, and let XX, YY be families of subsets of T with |XX| >= 4. Then there is a graph G1 with
S1(AX) <= S(AX) for X in XX, S1(Y) <= S(Y) for Y in YY, S1(AB) = S(AB), all other entropies >= those of S, such that
the local problem (1)-(3) of G1 on the |XX|-cube has a solution.
Why it suffices: G1 has g1 >= g; local extraction plus an A-B edge of weight g1 - g gives S' <= S - g b on the positive terms and >= on the
negative terms of any inequality whose positive terms lie in XX, YY and AB, so e(S) >= g e(b_AB) for every valid e. That is CLAIM(5).
Theorem A removes |XX| <= 3. Part (i): local problem solvable when no component of the reduced pair graph on W has two cycles (for
|XX| = 3 this is Theorem A). Part (ii): with five terminals G1 can be chosen with such a W. Part (ii) is false for six.
Honest size of the gap: Lemma M is weaker than CLAIM(5) only by the case |XX| <= 3 and by asking for a G1 of a special form. In part (i) the
labels off W (joins and meets) still need the size argument of steps 2-3, which for m = 3 came free from |Om| = |z|.

## 6. Next attacks, in order
1. Part (i) for m = 4 with W having one cycle: same halving with uneven shares, then the size steps for the middle labels.
2. The theta pattern (3,3,3) at t = 6 as an independent second counterexample family; then try to place 5 terminals and 3 inner
   vertices on its 8 vertices. This is the smallest pattern that could refute CLAIM(5).
3. Finish (B3) with G emptied, and extend the emptying test to (B4)-(B6) and to the catalogue rows.
