> Internal check made inside the project with AI tools on 22 December 2026. It is not peer review or outside review.

# Referee report on QG3_LANE1.md, sections 2, 3 and 5 (22 Dec 2026, 14:06)
Read: sections 2, 3, 5 of QG3_LANE1.md; sections 3 and 4 of arXiv 2508.21823 (GHH). The author's code was not opened or run.
My program, from the statements only: lcc/referee_qg3/test_qg3.py, log test_qg3.log (exact integers, one process, 2 s).

| Statement | Verdict |
|---|---|
| Count identities (1), criterion b_co = b_ci = b_oi = 0 | ACCEPT |
| Lemma 1 | ACCEPT |
| Theorem 1, both directions | ACCEPT (one citation to add) |
| Lemma 2 | ACCEPT |
| Theorem 2 | ACCEPT |
| Theorem 3 | ACCEPT WITH FIXES. The deduction is valid; A2 as written is not what GHH give and is false for touching regions in d >= 3 |
| Section 5 (HAND) | label is right; one sentence to add |

So the combinatorial part (Lemmas 1, 2, Theorems 1, 2) is proved. Theorem 3 is a conditional statement: "PROVED" covers the deduction, never A1-A3.

## 1. Identities (1): ACCEPT
J separating c, o is cT with o outside: sum_T q_T. J separating o, i is cT with i in T (r_i) or T with i in T (m_i). J separating c, i is cT with i not in T
(b_co - r_i) or T with i in T (m_i). T empty and T full are included. Solved: 2r_i = b_co + b_oi - b_ci, 2m_i = b_oi + b_ci - b_co. So b_co = r_i = m_i = 0 is the same
as b_co = b_ci = b_oi = 0, which is exactly when b_co S(c) + sum r_i tau_i + sum m_i S(B_i) vanishes for generic values. The example Q = I(B:c) + I(B:o) with a
fourth party D is right (Q_vac = 2 S(B), and the q-sum is h(0) - h(b) - h(d) + h(b+d) <= 0). Without D the q-sum is zero, so D is needed.

## 2. Lemma 1: ACCEPT
Total weight is 2Y, so S(cT) = min(Y-s+y(T), Y+s-y(T)) and S(T) = min(y(T), 2Y-y(T)) = y(T). Expanding gives b_co Y - s b_co + sum (r_i + m_i) y_i - 2 sum q_T (y(T)-s)_+.
Ends: s = 0 gives S(cT) = Y - y(T), S(o) = 0; s = Y gives S(cT) = y(T), S(c) = 0. Both agree with (2). No sign or positivity of Q is used.

## 3. Theorem 1: ACCEPT
- F <= 0 on [0,Y] is validity on the star. F = 0 for s >= Y. For s <= 0, F = sum r_i y_i - s b_co = 0, since r_i = 0 where y_i > 0.
- General h: only the finitely many points y(T), all in [0,Y], matter. The piecewise linear interpolant of a concave h there is concave, so it equals affine minus nonnegative
  multiples of (t - t_j)_+ at interior points t_j. No continuity of h is needed. Affine part: a b_co + b sum r_i y_i = 0. Complete.
- Converse: for superbalanced Q, (2) is Q(star) = -2F(s), and stars with w_c + w_o = W/2 are exactly the pairs (y, s) with 0 <= s <= Y, s = w_o. Both directions hold.
  The test over y > 0 (GHH) and over y >= 0 (here) agree, because F is continuous in y.
- To add: "valid static inequality => valid on star graphs" is the graph model of Bao et al. 2015; cite it. Only star validity is used.
- Do not read more into the converse: passing says nothing about stars in which every pair carries less than half the weight (e.g. six equal legs).

## 4. Lemma 2: ACCEPT
- Leg over half: only one leg can exceed W/2. Cutting it to W - w_j gives a new total 2(W - w_j), the leg is exactly half, and every cut is unchanged.
- With all legs <= W/2, I(i:j) = (2w_i + 2w_j - W)_+. The removal step is right in all three cases of J; new legs are >= 0 and <= half of the new total, so the formula for I
  applies again at the next step.
- Several positive pairs at once: I(k:l) is zero on the Bell pair ij for {k,l} != {i,j}, also when they share one leg (1 + 0 - 1). So the other I are unchanged, I(i:j) becomes 0 and
  stays 0. "At most once" is proved, the process stops after at most n(n-1)/2 steps, and the coefficients are the I/2 of the ORIGINAL star in any order.
  Checked up to 6 simultaneous pairs, triangles included.

## 5. Theorem 2: ACCEPT
b_kl(I(i:j)) = 2 if {k,l} = {i,j}, else 0, so b(Q') = 0. Q'(S) = Q'(S*) = Q(S*) >= 0. Every step is linear, so real coefficients are fine; no rational approximation is used.
Even b_ij >= 0 is not needed here. Q' is valid on stars, not on all graphs, as the author says.

## 6. Theorem 3: ACCEPT WITH FIXES
**What is right.** At one fixed regulator all S(J) are finite numbers, the split Q = sum (b_ij/2) I(i:j) + Q' is linear algebra, and A1 with b_ij >= 0 gives Q >= Q' there. GHH prove
(19), (20), (50) for any superbalanced quantity, valid or not, so using them for Q' is allowed. On every bulk ray Theorem 2 gives a nonnegative integrand.

**Fix 1: A2 is not exactly GHH.** Two clauses are the author's, not theirs. (a) "Converges": GHH never discuss it. The measure is sin^(d-2)/cos^(d-1), so h must fall off like a
normalisable perturbation, h = O(cos^d theta), i.e. no change of the boundary metric. (b) "The tilt is removed last": GHH only say the entropies can be regulated by making L
slightly spacelike (text and footnote 9), and for (20) they use another regulator, one that keeps or drops whole null rays (footnote 10). They give no order of limits.

**Fix 2: with the tilt removed last, A2 is false when two non-central regions share an edge (d >= 3).** Exact example, d = 3, null plane (conformal to the cone), Q = Q' = MMI:
c = {u<0}, o = {u>1}, i = {0<u<1, x<0}, j = {0<u<1, x>0}, on the spacelike plane v = -tau u. Send the cutoff to zero first; -I3 is then finite and conformally invariant. The map
(u, v, x) -> (u, v/beta^2, x/beta), a boost times a dilatation, fixes all four regions and changes tau. So -I3(vacuum) = K is the SAME for every tau > 0, and tau -> 0 gives K, not 0.
K > 0: boost to a static slice, where this is RT with strip width w. The rotation (x,y) -> (-x,w-y) sends ic to its complement, so gamma(ic) contains the vertical line x = 0, y = w/2;
gamma(jc) is its mirror image in x and contains the same line. They cross there transversally (otherwise, by unique continuation, gamma(ic) would be a flat plane). In the
cut-and-paste proof of MMI the candidate surface for c then has a corner, so it is not minimal and the inequality is strict.
Reason: at fixed tilt i and j share a boundary of positive proper length, so I(i:j) diverges with the cutoff and neither (19) nor (20) holds term by term.
With the tilt removed first, (19) and (20) hold, but then S(null region) drops below the cutoff scale and A1 fails: I(c:B_i) = S(B_i) - [S(cB_i) - S(c)] can be negative (the
author's own gap (iii)). So for touching regions A1 and A2, as written, are never both true, and "every light-cone configuration" is not justified.
Consequence: the sign is not in danger in d = 3. Q' restricted to {c, o, i, j} is alpha_ij (-I3), and alpha_ij = Q'(unit four-leg star)/2 >= 0, so each shared edge adds
alpha_ij K >= 0 (HAND). In d >= 4 the edge term grows as the tilt goes to zero and lower-dimensional corners also contribute; I did not settle the case where all alpha_ij = 0.

**Fix 3: "first order around the vacuum" is missing from the statement.** It appears only inside A2 and as O(eps^2). It must be in the title and in the "Then" line, with eps > 0
(for eps < 0 the sign flips; GHH take eps > 0). The result does not say Q(S_psi) >= 0: if the first-order number is 0 and all b_ij = 0, the sign is open.

**Fix 4: say in which sense the right side is meant.** Q(S_psi) can be +infinity without a regulator when some b_ij > 0. The inequality holds at each regulator, and the limit is taken in Q' only.
The regulator must keep S(J) = S(J^c), because I(i:j) with the purifier is used; shrinking the regions apart would not do.

**Corrected text.**
> **Theorem 3 (light-cone configurations, first order around the vacuum; conditional on A1-A3).** Let Q be valid on star graphs. Fix a light-cone configuration with centre c and outer
> region o, and perturbations (44) of the vacuum with eps > 0 and h = O(cos^d theta) at the boundary. Assume there is one family of regulators rho such that for each rho all
> S^rho(J) are finite with S^rho(J) = S^rho(J^c), and
> (A1) S^rho obeys subadditivity for every pair of parties, purifier included;
> (A2) for every superbalanced R, lim_rho R(S^rho_psi) = eps * integral of sum_T r_T h(u_c + y(T))/4G + O(eps^2) (GHH 19, 20, 50; existence of a common rho is our assumption, not theirs);
> (A3) h is concave along each ray (Einstein + null energy, GHH 57, 58).
> Then Q(S^rho_psi) >= Q'(S^rho_psi) for every rho, and lim_rho Q'(S^rho_psi) = eps N + O(eps^2) with N >= 0. Hence liminf_rho Q(S^rho_psi) >= eps N + O(eps^2). Nothing is claimed at order eps^2.
> *Where A1 and A2 can hold together (HAND).* If the angular sets R_i of the non-central regions have disjoint closures (always so in d = 2): cutoff to zero first, tilt last. If two of
> them share an edge, that order fails in d >= 3; use a tilt that depends on the angle, with proper width far below the cutoff near shared edges and far above it elsewhere, or
> keep the extra term, which is alpha_ij K >= 0 per shared edge in d = 3.

Disjoint closures lose nothing in the test itself: every b_i(theta, Omega) is still positive on every bulk ray and can take any values (GHH after eq. 64).
The same correction applies to the line "GHH vacuum: S(T) = sum of S(B_i)" in section 2: it needs non-touching regions, or width below the cutoff.
The replacement of the 26 ordered pairs stands once Theorem 3 is restated: it uses only the sign of I(A:B). Gaps (i)-(iv) are described correctly; in (iii) the thin direction is called
Du_B, in (iv) it is Dv_B, please unify; the condition in (iv) is sufficient, not necessary (it drops Du_A/Du_total < 1).

## 7. Section 5 (HAND): label correct
Both crossing inequalities check: f increases in Du and Dv, and f_uu, f_uv, f_vv <= 0. The end-point terms may be negative, i.e. negative Bell pairs between neighbouring strips. For
Q with b_ij > 0 the sentence "obeys every static inequality" then needs the positive cutoff area term at each end point (cutoff to zero first). Add that. No theorem uses section 5.

## 8. Exact test
| Test | Cases | Failures |
|---|---|---|
| (1) and (2), every unit vector Q, all y in 0..3, all s in 0..Y, n = 3-5 | 17,274 for (2) | 0 |
| same, n = 6-8, many with s in {0, 1, Y-1, Y} | 10,922 | 0 |
| Lemma 2, all sorted legs 0..6, n <= 5; random n = 4-7 (all runs with controls: 728 stars with a leg over half, 2,131 with two or more positive pairs) | 784 + 1,500 + 400 | 0 |
| Theorem 2 as the exact identity Q'(S) = Q(S*), arbitrary integer Q | 400 | 0 |
| Theorem 1, random superbalanced Q (243 negative on some star): stars <=> concave test | 500 | 0 |
| Theorem 1, MMI, five-party cyclic, GHH Q5 and Q7, all ordered pairs | 408 | 0 |

Controls, all failing as they must: (2) with b_ci for b_oi (306 of 600), Lemma 2 with I for I/2 (100 of 100), Lemma 2 on two-vertex trees (100 of 100), the negatives of the four known
inequalities, Theorem 1 without the b = 0 hypothesis. My first run printed two "control did not fail" lines: the unaltered identities (1) had been labelled as controls. I fixed the label, not the test.
Not checked: lcc_test.py itself, "for the seven facets only b_AB != 0", the 30 passes, sections 4 and 6, JC eq. 15.
