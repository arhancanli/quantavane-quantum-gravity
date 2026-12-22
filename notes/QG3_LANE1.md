# QG3 lane 1: the new inequalities on light cones (22 Dec 2026, 13:57). Refereed 14:06 (INTERNAL_CHECK_QG3.md): combinatorial part ACCEPT, Theorem 3 restated below as a conditional statement.
Labels: PROVED = full proof here; HAND = sketch; exact = integer or rational arithmetic. GHH = arXiv 2508.21823. JC = 2611.21726.

## 0. Result in plain words
1. Exact, two programs: all seven JC facets pass for ALL 28 pairs (centre, outer region), over all sizes. No sampling left.
2. PROVED: every valid static inequality passes the light-cone test wherever the vacuum configuration saturates. No superbalance, no
   contraction map. Proof: the test is the inequality evaluated on a star graph.
3. PROVED: where it does not saturate, subtract (b_ij/2) I(i:j) for each pair; the superbalanced rest still passes for every pair. So the
   other 26 ordered pairs need only I(A:B) >= 0. No divergence, no regulator, no touching.
4. Consequence: a valid inequality can never fail this test, so the test cannot separate the static and time-dependent cones. Passing
   it is not evidence about the new facets in particular: the seven remainders and (78) of 2601.09987 are NOT valid and pass it as well (section 4).
It says nothing beyond first order around the vacuum on a light cone (section 6).

## 1. Intuition
On the light cone each bulk null ray meets every HRT surface once, at position u_c + y(T) for the region cT (c = centre, T = other regions,
y(T) = sum of sizes). A matter shell crossing the ray at position s changes areas by a concave function with one kink at s. That kink,
as a function of T, is the min cut of a star: legs y_i to the regions, leg s to the outer region o, leg Y-s to c. So to first order a
light-cone spacetime is vacuum plus a positive sum of static star graphs. Extremal case: s between two of the values y(T). The null
energy condition does the work: it makes the sum positive. Limit: first order only, and only stars with two legs holding half the weight.

## 2. Set-up, re-derived from GHH sections 3 and 4
Parties P (purifier included). Q(S) = sum_J Q_J S(J), J running over bipartitions. b_ij(Q) = sum of Q_J over J separating i and j
= Q on a Bell pair ij. Valid => b_ij >= 0. Superbalanced <=> all b_ij = 0. Fix c, o. Let q_T = coefficient of cT | rest (o in the rest),
p_T = coefficient of T | rest (c, o in the rest), r_i = sum_{T has i} q_T, m_i = sum_{T has i} p_T. Counting separations:
  sum_T q_T = b_co,   r_i + m_i = b_oi,   b_co - r_i + m_i = b_ci.                                                     (1)
GHH vacuum (non-touching regions, or width below the cutoff): S(T) = sum of S(B_i) (null regions, their eq. 19), S(cT) = S(c) + sum of tau_i (eq. 23). So Q vanishes on the vacuum when
b_co = b_ci = b_oi = 0 for every region i present. Perturbation (44), eq. 47: dS(cT) = eps * integral over rays of h(u_c + y(T)), dS(T) = 0, h concave
by Einstein + null energy (57, 58). Test for all y >= 0:  sum_T q_T h(y(T)) >= 0 for every concave h.
Role of the purifier: c and o hold the two tips p, q of the cone; swapping them sends y(T) to Y - y(T) and changes nothing (GHH 65, 66).
So there are 28 unordered pairs. lcc_test.py's 30 + 26 ordered pairs are 15 + 13 unordered ones.
**Check of lcc_test.py.** Reduction, purifier handling, sizes on y >= 0 and prefix sums are right. One criterion is wrong in general: it calls a pair
saturating when the reduction is balanced (r_i = 0, b_co = 0), but (1) then allows b_ci = b_oi != 0. Example: Q = I(B:c) + I(B:o) with a
fourth party D is valid, and the old code prints FAIL (lane1/oldtest_flaw.py). Correct criterion: b_co = b_ci = b_oi = 0. For the seven facets only
b_AB != 0, the two criteria agree, and the 30 passes stand.

## 3. Theorems
**Lemma 1 (star identity). PROVED.** y_i >= 0, Y = sum y_i, 0 <= s <= Y. Star with one inner vertex and legs c: Y-s, o: s, i: y_i. Then
S(cT) = Y - |y(T)-s| and S(T) = y(T), and
  Q(star) = b_co (Y-s) + sum_i b_oi y_i - 2 sum_T q_T (y(T)-s)_+ .                                                     (2)
Proof. Inner vertex on either side: S(cT) = min(Y-s+y(T), s+Y-y(T)); S(T) = min(y(T), 2Y-y(T)) = y(T). Use |t| = 2t_+ - t and (1). QED

**Theorem 1. PROVED.** Let Q be valid on star graphs (in particular any valid static inequality, by the graph model of Bao et al. 2015, real coefficients allowed). If b_co = b_ci = b_oi = 0 for every
i with y_i > 0, then sum_T q_T h(y(T)) >= 0 for every concave h. Conversely a superbalanced Q passes for all pairs (c, o) if and only if
it is >= 0 on every star in which two legs carry exactly half the total weight.
Proof. By (2), F(s) = sum_T q_T (y(T)-s)_+ <= 0 for 0 <= s <= Y. For s >= Y, F = 0. For s <= 0, F = sum_i r_i y_i - s b_co = 0 by (1). On the
finite set {y(T)} a concave h equals an affine function minus a nonnegative combination of functions (t-s)_+ ; the affine part
gives a b_co + b sum_i r_i y_i = 0. Hence the claim. The converse reads the same lines backwards: each such star is (2) for its two heavy legs. QED
(This is weighted majorisation, GHH eq. 69, without integrality or a contraction map.)

**Lemma 2 (stars release Bell pairs). PROVED.** Every star vector is sum_{i<j} (1/2) I(i:j) * (Bell pair ij) + (a star vector with all I(i:j) = 0).
Proof. Total W. A leg w_j > W/2 can be cut to W - w_j without changing a min cut. So let all w <= W/2; then I(i:j) = (2w_i + 2w_j - W)_+. If
g = w_i + w_j - W/2 > 0, replace the legs by w_i - g = W/2 - w_j >= 0 and w_j - g >= 0 and add an edge ij of weight g; the new total is W - 2g.
J with i, without j: g + min(w(J)-g, W-g-w(J)) = min(w(J), W-w(J)). J without i, j: w(J) <= W - w_i - w_j = (W-2g)/2, so the cut stays w(J).
J with both: complement. New legs are <= half the new total (w_i - g = W/2 - w_j <= W/2 - g since g <= w_j; the others are <= W/2 - g), and I(i:j) is now 0.
I(k:l) of any other pair is unchanged, because it is linear in S and vanishes on the Bell pair ij. So each pair is used at most once. QED
(JC eq. 15 has this for one pair on all tree graphs. The star case, all pairs at once, is what is used here.)

**Theorem 2. PROVED.** Let Q be valid and Q' = Q - sum_{i<j} (b_ij/2) I(i:j). Then Q' is superbalanced and passes the majorisation test for every pair (c, o).
Proof. I(i:j) is 2 on the Bell pair ij and 0 on the others, so b(Q') = 0. On a star S = Bell part + S*, with every I zero on S*:
Q'(S) = Q'(S*) = Q(S*) >= 0. Apply Theorem 1 to Q'. QED   Q' need not be valid: for the JC facets it is not (section 4).

**Theorem 3 (light-cone configurations, first order around the vacuum; conditional on A1-A3).** Let Q be valid on star graphs. Fix a light-cone configuration with centre c and outer
region o, and perturbations (44) of the vacuum with eps > 0 and h = O(cos^d theta) at the boundary. Assume there is one family of regulators rho such that for each rho all
S^rho(J) are finite with S^rho(J) = S^rho(J^c), and
(A1) S^rho obeys subadditivity for every pair of parties, purifier included;
(A2) for every superbalanced R, lim_rho R(S^rho_psi) = eps * integral of sum_T r_T h(u_c + y(T))/4G + O(eps^2) (GHH 19, 20, 50; existence of a common rho is our assumption, not theirs);
(A3) h is concave along each ray (Einstein + null energy, GHH 57, 58).
Then Q(S^rho_psi) >= Q'(S^rho_psi) for every rho, and lim_rho Q'(S^rho_psi) = eps N + O(eps^2) with N >= 0. Hence liminf_rho Q(S^rho_psi) >= eps N + O(eps^2). Nothing is claimed at order eps^2.
*Where A1 and A2 can hold together (HAND).* If the angular sets R_i of the non-central regions have disjoint closures (always so in d = 2): cutoff to zero first, tilt last. If two of
them share an edge, that order fails in d >= 3; use a tilt that depends on the angle, with proper width far below the cutoff near shared edges and far above it elsewhere, or
keep the extra term, which is alpha_ij K >= 0 per shared edge in d = 3.
The deduction from A1-A3 is PROVED; A1-A3 themselves are assumptions. Touching regions in d >= 4 with all alpha_ij = 0 are open.
Proof. First step: A1 and b_ij >= 0. Second: A2, A3 and Theorem 2, ray by ray. QED

**The hand argument for the 26 ordered pairs.** It is replaced by Theorem 3, which uses only the sign of I(A:B). As written it had four gaps:
(i) If {A,B} = {centre, outer} and the other regions cover every ray, A and B do not touch: they are null-separated and there is no UV divergence.
(ii) If B covers no ray, I(A:B) = 0 and all the weight is on Q', which the old run never tested.
(iii) Null regions have no entropy below the cutoff. In d = 2, I(A:B) = (c/6) log[Du_A Dv_A Du_B Dv_B / (Du_AB Dv_AB eps^2)], which tends to
      +infinity only if eps^2 -> 0 before Du_B -> 0; in the other order it goes negative and the formula is meaningless.
(iv) If a ray leaves A, crosses a gap and then enters B, I(A:B) can be exactly 0 (d = 2: when Du_B Dv_A Dv_B < Du_gap Dv_gap Dv_total). This is not a
      light-cone configuration in GHH's sense, so neither the test nor Theorem 3 applies. See section 5.

## 4. Exact computation (lcc/lane1)
exact_lcc.py: for each pair and each up-closed set K of positive terms, "Q(star) >= 0 for all y >= 0, 0 <= s <= Y" is one linear program; its rational dual is stored.
Only up-closed K matter, because {T : y(T) > s} is up-closed. verify_lcc.py (own parser, standard library, no shared code) recounts all K and checks every dual.
- Seven facets: 28 of 28 pairs each, 196 pairs, 21,420 certificates, 0 bad or missing. For A or B as centre or outer region this is (2) with the Bell terms kept.
- Seven remainders Q' = facet - I(A:B): 28 of 28 pairs each (exact_lcc.py only; the second program checked them on 1,500 random stars each). Q' is NOT valid: it is
  negative on the JC rays, which saturate the facet and have I(A:B) > 0.
- Controls: MMI, SSA and three six-party facets pass all pairs; minus MMI and the three negated facets fail on all pairs. Published cases reproduced: 2601.09987 (53)
  passes with purifier 6 and fails on (1,2), as they say; their (78), not valid, passes all 21 pairs. (78) was also >= 0 on 60,000 random stars (NUMERICAL).
- Identity (2): 0 failures in 2,100 random integer stars against direct cuts. Lemma 2: 0 failures in 1,500 stars, all subsets.
Re-run, in lcc/lane1:  P=python3;  $P -I -B exact_lcc.py  (2 min);  $P -I -B verify_lcc.py  (20 s).
The first run was killed at 13:49 by the lab governor (memory); exact_lcc.log is the complete second run.

## 5. Null-separated regions (gaps along a ray). HAND, leading order only
Tilt the cone slightly. Per angle the thin regions form strips with boundary points 1..m and interval costs f(j,k) = -kappa (Du Dv)^(-(d-2)/2) (d = 2: a log).
f obeys both crossing inequalities f(ik)+f(jl) >= f(ij)+f(kl) and >= f(il)+f(jk) for i<j<k<l, since f increases in Du, Dv and its second derivatives are <= 0.
These are the Kalmanson conditions, so f is a nonnegative sum of circular splits plus end-point terms, and minimal pairings are min cuts of a planar graph. So the leading
divergent part obeys every static inequality. NOT covered: d >= 3 when that leading part cancels. For d = 2 (three bulk dimensions) Czech-Dong 2019 is the general result.

## 6. What is known already, and what this says about HRT
KNOWN, not ours:
- Superbalanced + contraction map => passes: 2601.09987 (Thms 1-3) and 2601.09989 (section 2), independently.
- 2601.09989 section 2.2 assumes only balance, not superbalance: for an outer region with b_oi = 0 and any centre, the k largest terms are dominated for every k. The JC facets come with
  contraction maps, so the 30 passes already FOLLOW from that paper. Do not present them as a finding.
- 2612.19239 announces (Grimaldi et al., to appear) that a real contraction map suffices for the test; since every valid inequality has one, that covers all valid superbalanced
  inequalities. Theorem 1 for superbalanced Q is therefore an ANNOUNCED result with a different, short proof here. Not found on arXiv by one web search on 22 Dec; one API query came back empty.
- 2601.09987 Thm 5 already evaluates valid inequalities on star graphs (for region dominance). Star = majorisation is the same trick with other weights.
Not found in the ten papers searched for "star" (prior-art lane to confirm): identity (2) and the "if and only if" in Theorem 1; Theorem 2; non-superbalanced Q at every pair without contraction maps.
JC's remark that null reductions of non-superbalanced inequalities need not be valid or pass is right: it happens at pairs with b_ci or b_oi != 0. Theorem 2 is the corrected statement.

WHAT IT SAYS ABOUT HRT. No valid static inequality, new facets included, can be violated at first order around the vacuum in a light-cone configuration. That is all.
- Not covered: second order in eps where the first order vanishes; states far from the vacuum; perturbations outside (44); regions off a common cone; gaps along a ray; corrections to
  Einstein gravity. GHH say they know of no other systematic non-trivial saturation; they do not prove there is none.
- It is not evidence that the HRT cone equals the RT cone beyond what 2601.09987 and 2601.09989 gave. By section 1 the first-order light-cone entropies are themselves static, so this
  class could not have shown a difference.
- Other evidence cited by GHH: Czech-Dong 2019 (three bulk dimensions), Bao-Mezei 2018 (large regions, late times), Caginalp 2020 (Vaidya), Erdmenger et al. 2017, Grado-White et al. 2025,
  Bousso-Kaya 2024; MMI holds in general (Wall). Those inequality checks predate the JC facets; any that relied on a list of known facets does not cover them.
- 2602.04888 (Zhao) is different in kind: a conditional theorem that a static graph reproduces HRT when every pair of surfaces has a nonempty "exposed region". It would cover all valid
  inequalities at once. The nested case is open there. I read about two thirds of it, through a summariser, and did not check whether light cones meet its hypothesis.

## 7. Next, in order
1. Fresh referee on section 3 (one page).  2. Second order: Q' where the first-order term vanishes (the ray integral is zero exactly when h is affine between the values y(T) that matter).
3. A configuration that is not a star to first order: two light cones, or gaps in d >= 3 where section 5 cancels. A real test needs a non-tree graph, because by JC eq. 15 even the invalid remainder Q' is >= 0 on every tree.
"Five" does not enter here: Theorem 2 holds for any number of parties because stars always release their Bell pairs. It has no bearing on CLAIM(5).
