# Hostile check of snippet.tex (light cones, touching regions). Written 22 Dec 2026, 19:36
Fresh reader inside the project, AI-assisted. Not outside review. I read snippet.tex and checked it before I opened NOTES.md.
My own programs: check_ref.py, log check_ref.log (numpy, 40 MB, under 1 s, no code of the author used).

**Overall: the theorem is CORRECT AFTER FIXES. I found no counterexample and no missing estimate that breaks it. The fixes are three definitions, two short arguments, and wording.**
What it proves is a statement about the FIRST-ORDER COEFFICIENT at two families of regulators. It is not a statement about HRT entropies at a fixed small perturbation.

## Verdict per step
| Step | Verdict |
|---|---|
| Slices | CORRECT. t^2-x^2-z^2 = tau^2 and the induced metric hold to 2e-14 (check 1). The slice is totally geodesic, so vacuum HRT is RT on it. |
| Regions | CORRECT AFTER FIX 2 (every R_i must be nonempty) |
| Entropies, (R1), (R2) | CORRECT AFTER FIXES 1, 3, 4 (surface at delta = 0; the first-order rule is an assumption; R1 mixes two cutoffs) |
| 1 slab | CORRECT for delta > 0. For delta = 0 see FIX 1 |
| 2 hugging | CORRECT |
| 3 barrier | CORRECT |
| 4 central surfaces | CORRECT |
| 5 concavity, (Hh) | CORRECT for k in C^3. Signs and boundary term confirmed numerically (checks 2, 3) |
| 6 (R2) | CORRECT AFTER FIX 5 (one missing clause in the upper bound of (eq:excess)) |
| 7 strips | CORRECT AFTER FIX 6 (the uniqueness sentence is not a proof as written; a proof is below) |
| 8 vacuum part of (R1) | CORRECT |
| Text around the theorem | CORRECT AFTER FIXES 7, 8 (wording, credit) |

## Fixes
**FIX 1, surface at delta = 0.** For delta = 0 every P(W) is infinite, so "the minimiser" and "the largest minimiser" mean nothing. For Lipschitz edges the usual cut-and-paste argument does not
repair this: at depth t two candidates can differ on a set of area about t^(2-d), which does not go to 0. Repair: let W_R at delta = 0 be any limit of W_R^{tau,delta} for delta -> 0
(it exists by compactness and is locally area minimising). Everything used later is inherited, because Steps 1, 2, 3 and the hemisphere barriers are uniform in delta: subgraph in s, slab, hugging, barrier.
Every such limit gives the same limits for tau -> 0. Say also that regions are named by the side without o, since "largest" is not symmetric under complement.

**FIX 2, nonempty R_i.** The text allows R_i empty. Then "|R_i| > 0" (Step 8) and "s_i -> infinity" (Step 6) are false, and e(S) -> +infinity fails if (eq:where) fails only through that i.
This is gap (ii) of the old argument ("B covers no ray") in a mild form. Repair: "nonempty open sets R_i; if a party has no region, first delete it from e". In d = 2 this means at most two outer regions.

**FIX 3, the first-order rule is an assumption.** "The first-order change of the entropy is eps delta S" is asserted. Write: "We assume, as in GHH (47), that at fixed (tau, delta) the regulated HRT area in the metric
g_0 + eps delta g is S_0 + eps delta S + o(eps)." This includes the pieces of the surface that lie in the floor, which GHH do not discuss. If the minimiser is not unique, the true change for eps > 0 is
the smallest value over all minimisers, not the value on the largest. The limits do not change: Step 4 only needs a bounded area per cell, and in Steps 6 and 7 every minimiser has the same limit. Say so.
Say also that eps -> 0 comes first, at fixed regulator. In an orthonormal frame of Sigma_tau the perturbation has size eps/tau^2, so the expansion is not uniform.

**FIX 4, (R1) mixes cutoffs.** The vacuum part is taken at delta, the first-order part at 0. Add one line: gamma_R at depth t lies within C t of the edge of R, so the first-order part from depth t is at most C(tau) t^2,
and delta S^{tau,delta}(R) -> delta S^tau(R) along the sequence of FIX 1. Then (R1) is one honest family: S_0 + eps delta S at the same delta, delta -> 0, then tau -> 0.

**FIX 5, upper bound in (eq:excess).** With gradient C tau/(chi - delta) near E, the quadratic bound for sqrt(1+p^2) - 1 gives the integral of tau^2/(chi - delta), which diverges at the floor. Use
sqrt(1+p^2) - 1 <= min(p, p^2/2). Depths chi - delta < tau then give tau^2 delta^(1-d), the rest gives the log. The stated bound is right.

**FIX 6, uniqueness of the strip surface.** Unions of locally minimising sets need not be locally minimising, so "the largest and the smallest one" needs a proof. A clean one: the profile z(sigma) of the strip surface
Gamma_b is concave (z'' = -(d-1) z*^(2d-2) z^(1-2d) < 0), so dilations about the middle of the strip give surfaces Gamma_b' that foliate the half-space. A limit W of the W_J/tau is bounded in depth (Step 2) and contains
half-balls over balls inside the strip. Shrink Gamma_b' from outside and grow it from inside. At a first contact, after a translation along the strip if contact is at infinity, the strong maximum principle
gives equality, and the hemisphere barriers exclude b' != b. So W is the set under Gamma_b.

**FIX 7, wording.**
- "So no valid inequality is violated at first order around the vacuum on a light cone" is too strong as a sentence on its own. Replace it by the statement at the end of this file. If n(e) = 0 the theorem gives no sign.
- "All light-cone configurations" -> "all light-cone configurations with Lipschitz data" (u_c Lipschitz and bounded, R_i Lipschitz). Jumps of u_c are not covered.
- "This is a normalisable perturbation" is fine; "all normalisable perturbations" (NOTES) is not. A bulk scalar of dimension D gives k of order chi^(2D-d), which is not C^3 for many D. Such matter is excluded.
- (R2) gives subadditivity only in the limit (liminf I >= 0), not at each regulator as (A1) asks.

**FIX 8, credit.** The physical conclusion is already in print, see (g). Only the regulated proof and the extensions may be called new.

## The questions asked
**(a) Is the vacuum part an exact min cut?** Yes, for delta > 0. Same slice, same floor chi = delta for all regions, floor cost counted, all areas finite, homology trivial (a ball), S(R) = S(complement). Submodularity holds with the
floor term. The cells of the finitely many minimisers form a graph whose min cuts are the S_0(R). The half-density trick of Step 8 stays inside this class, because the density depends only on theta. I recomputed (eq:release): S_0(cJ) - S'(cJ) lies in
[A_D/2, A_D/2 + omega], S_0(J) = S'(J), so the inequality holds with the stated omega.

**(b) Order of limits.** Fixed regulator, then eps -> 0, then the regulator. (R1): delta, then tau. (R2): tau = delta^((2d-1)/4). Exponents recomputed for d = 3, 4, 5, 10 (check 5): tau/delta -> 0, excess delta^(1/2), floor area -> infinity, first order on the floor
delta^(1/2), edge cut -> 0. For d = 2, tau/delta -> infinity, so d >= 3 is needed. "First-order term bounded, vacuum part to +infinity" is used only when (eq:where) fails, and both halves are proved there. It
shows that a positive area term dominates the first-order truncated value. It says nothing about a finite part, and nothing about the O(eps^2) terms.

**(c) First-order rule.** Assumed at fixed (tau, delta), see FIX 3.

**(d) Edges, corners, dimension.** Only two facts about E are used: its rho-neighbourhood has measure <= C rho, and E has locally bounded (d-3)-area. Both hold for finitely many Lipschitz R_i, also where three or more regions meet. The cells near E contribute O(t)
at depth t (Step 4, recomputed), and the cut over E costs delta^((2d-3)/4) (Step 6). Checked for d = 2 (E empty, (i) only), 3, 4 and general d. Fractal edges, gaps along a ray and jumps of u_c are not covered.

**(e) (A3).** Recomputed by hand: the gauge equations, the cancellation of the chi^(d-2) terms in h, the conormal boundary term. Numerically: E_uu = -h_uu for a random gauge-fixed perturbation, also with u not affine, d = 2, 3 (check 2). The identity
H = int h - int Phi holds to 9 digits, d = 2, 3, with k_uu, k_uA, k_AB all nonzero (check 3). Sign: NEC gives E_uu >= 0, so h is concave, for eps > 0. The boundary terms cancel because sum q_J = 0, r_i = 0 and at most one R_i contains a given angle. True for C^3 normalisable
k with Einstein gravity and NEC. GHH's class (angular components only) is a special case.

**(f) Falsity of (A1), (A2).** The snippet does not assert it; NOTES does. Both statements are true, one number in NOTES is wrong.
- (A2), cutoff first, touching, d = 3, e_1 = MMI: confirmed by hand. c = {y<0}, i and j = {0<y<1, x<0 or x>0}, o = {y>1}. The rotation (x,y) -> (-x,1-y) sends ci to its complement, so gamma_ci contains the line x = 0, y = 1/2; gamma_cj is the mirror image
  and contains the same line. They cross there, the slope of gamma_ci is about -2/(pi z). Above the strip surface of ij (depth 0.835) the competitor for c is {y < min(f_ci, f_cj)}, which has a crease. So the MMI gain is K > 0. A linear-model bound gives K >= 0.03 L^2/4G (check 6).
  A boost with a dilatation changes the tilt and keeps all four regions, so K does not depend on tau: the limit is K, not 0.
- (A1), truncated areas without the floor term, tilt removed first, d = 2: confirmed, but NOTES says I(c:i) -> -infinity. That uses the log formula below the cutoff, where it does not hold. The regulated length goes to 0 there, and
  4G I(c:i) -> -log(1 + Du_i/Du_c), finite and negative (-0.5306 for Du_i/Du_c = 0.7, check 4). With the floor chi = delta used in the snippet the vacuum value tends to 0 from below, and the first-order term can be negative: k_uu = kappa > 0 gives H(ci) > H(c), so I < 0 (check 7). Correct NOTES.

**(g) Prior art.**
- GHH 2508.21823: the first-order formula for superbalanced quantities and the majorization test, no regulator analysis. Czech-Feng-Wu-Xie 2601.09989: superbalanced inequalities with a contraction map pass the test. GHHS (paper's refs).
- **Grimaldi-Headrick 2610.33905 (24 Oct 2026, Strings proceedings)** say in print: "We therefore conclude that no HEI can be violated by deforming a light-cone configuration." No proof with a regulator, no touching regions, and balance is said to hold for all HEIs, which Ju-Czech 2611.21726 refutes. It must be cited.
- Neuenfeld-Saraswat-Van Raamsdonk 1802.01585: RT surfaces on the bulk light cone, the cutoff in the angle theta that makes all light-cone entropies equal, a gauge with vanishing uu and uA components. Cite for the slicing cutoff and Step 5.
- Bao-Ferko 2608.25287, eq. (2.17), assume that the null limit exists and does not depend on the regulator. The edge term K shows that for touching regions the vacuum limit does depend on it.
- Zhao 2602.04888: a graph model for HRT under an exposed-region condition; no light-cone result. Grimaldi et al. 2612.19239: real contraction maps; nothing on light cones.
- arXiv listing search, Sept to Dec 2026 (two queries on hep-th/gr-qc abstracts): no paper with regulated light-cone entropies for touching regions or for non-superbalanced inequalities. This is a search of abstracts, not a proof of novelty.

**Old gaps.** INTERNAL_CHECK_QG3 fixes 1 (convergence and order of limits), 2 (touching regions), 3 (first order must be said), 4 (sense of the right side): closed, 3 and 4 after FIX 7. QG3_LANE1 section 3: (i) c and o only null separated: closed by
(eq:release). (ii) a region that covers no ray: back in a mild form, closed by FIX 2. (iii) null regions below the cutoff: closed by the floor term. (iv) gaps along a ray: excluded by the configuration.

**Not checked.** NOTES section 3, "PROVED: (R1), disjoint closures, u_c in C^{1,1}, vacuum combination -> 0", and the tau^(3-d) lower bound for d >= 4. They are not in the snippet. Do not print them as proved. I did not re-run lc_check.py.

## What may be stated
> Let the regions form a light-cone configuration with Lipschitz data and nonempty outer regions, which may touch. Regulate by the static hyperboloid slices and the cutoff chi = delta, with the floor counted. Assume classical Einstein gravity with NEC, a normalisable perturbation
> delta g = chi^(d-2) k with k in C^3, eps > 0, and the first-order rule for regulated HRT areas at each fixed regulator. Then for every valid inequality e the regulated vacuum value e(S_0) is >= 0 (this part needs no assumption). If the Bell coefficients of e at (c,o), (c,i), (o,i) vanish,
> for instance if e is superbalanced, the first-order coefficient converges to n(e) >= 0 when the cutoff is removed first and then the tilt (d >= 2). Along tau = delta^((2d-1)/4) (d >= 3) the vacuum part tends to 0 and the first-order coefficient to n(e). If some of these Bell coefficients do not vanish,
> the vacuum part tends to +infinity and the first-order coefficient stays bounded (first family), or the vacuum part dominates it (second family). So in these limits the first-order test finds no violation.

Must NOT be stated: that HRT entropies obey the static inequalities near the vacuum, or at any fixed small eps on the cone; anything at order eps^2 or when n(e) = 0; "unconditional"; independence of the regulator; "all normalisable perturbations"; exact subadditivity at finite regulator with the
perturbation; coverage of gaps, rough edges or jumps of u_c; that the absence of first-order violations on light cones is a new result. New are the regulated proof, touching regions, non-superbalanced inequalities, and perturbations with all components.

Sources: GHH read in full for sections 3 and 4.1 to 4.3; 2610.33905 section 4 read in full; 2601.09989, 2602.04888, 2608.25287, 2612.19239 searched for the light-cone and regulator passages only; 1802.01585 only through one machine summary (check it before citing).
The bound K >= 0.03 is from the linearised minimal surface equation; that K > 0 is the exact symmetry argument.

---
# Version 2: check of snippet_v2.tex and PAPER_CHANGES.md. Written 22 Dec 2026, 19:55
Checked files (sha256 start): snippet_v2.tex 66091ddaa29ca5af, PAPER_CHANGES.md 33cb437f2a7e8da4. Same reader as for version 1, AI-assisted, not outside review. No new numerical program was needed.

**Verdict: ACCEPT WITH FIXES.** The mathematics of the theorem holds as written, for every choice of the minimisers. I found no gap. The fixes F1 to F5 are wording: one credit, one abstract sentence, the meaning of (F), two scope phrases. R1 to R4 are recommended clauses in the proof.

## (1) The eight fixes
| Fix | In version 2 | Right form? |
|---|---|---|
| 1 surface at delta = 0 | Step 4, limits along subsequences; regions named by the side without o | yes; add R1 |
| 2 nonempty R_i | "Regions": nonempty, party without region deleted first | yes. Deleting a party keeps validity, nonnegativity on stars, (eq:where) and superbalance, because e'(b_pq) = e(b_pq) for the remaining parties |
| 3 first-order rule assumed | (F), floor pieces named, eps -> 0 first, size eps/tau^2 said, smallest value over the minimisers | yes; see F3 |
| 4 one cutoff in the cutoff-first family | (eq:cutofflimit); the theorem now uses S_0 and delta S at the same delta | yes |
| 5 min(p, p^2/2) | Step 7 | yes. Recomputed: tau^2 delta^(1-d) from chi - delta < tau, the log from the other depths near E, tau^2 delta^(2-d) from the rest |
| 6 strip uniqueness | Step 8, dilations of Gamma_b | yes; add R2 |
| 7 wording | Lipschitz data, C^3, no sign for n(e) = 0, no claim of subadditivity at order eps | yes, except F2, F4, F5 |
| 8 credit | first paragraph, PAPER_CHANGES items 1, 4, 7 | almost; see F1 |

## (2) The rewritten steps, line by line
**Step 4: CORRECT.** Local compactness holds since minimisers have bounded area in unit balls, and Steps 1 to 3 pass to the limit, their constants being free of delta. The edge of R is compact with finite (d-2)-content, so C(tau) t^(2-d) unit balls cover the
part at depth t, floor included. Each has bounded area, and the trace is at most C(tau) t^d. The sum over depths below t is C(tau) t^2. The reduction "it is enough to treat the limit surfaces, uniformly in their choice" is valid: for fixed tau take a sequence of delta that realises the
limsup, then a subsequence on which all W_R converge. Uniformity follows because Steps 5 and 8 allow an arbitrary choice of limit surface for each tau.

**Step 5: CORRECT, for every minimiser.** I tried to break the new area bound.
- Bound. Q' is the doubled cell, W' equals {s<a} over Q' and W elsewhere. All of gamma over Q' lies in |s-a| <= tau omega, W contains s < -m0 tau and misses s > m0 tau, so W contains {s < a - tau omega} and misses {s > a + tau omega} over Q'. The new area is at most C for the sheet
  plus 2 tau omega * C t^(d-2) * t^(1-d) = Cx for the wall. So area <= C(1+x). No graph property and no uniqueness is used. Several sheets over one point are allowed.
- Then int w^2 <= C(1+x) min(1, x^2) (stationarity for the second factor, w <= 1 for the first), and (1+x) min(1, x^2) <= 2x^2 for all x >= 0. With x = tau omega/t this gives C t^(d-2) omega^2. The other term is C t^d (1+x) <= C(t^d + t^(d-1) tau), and its sum over cells at depth t is C(t^2 + t tau).
- Non-unique minimisers: two minimisers for the same cJ both satisfy the barrier (eq:barrier), which comes from half-spaces that are the only minimisers for their floors. So omega is small away from E for both, and both have the same limit.
- Touching regions: near E one only has omega <= 2 m0. For t much smaller than tau, x is large and the surface may be steep, with area up to C tau/t per cell. The contribution is still at most C t^(d-2) per cell, over a set of measure Ct, so O(t) at depth t. This holds for any number of regions at a corner.
- The doubled cell stays above the floor because t >= 2 delta. The remaining layer chi <= 2 delta is treated in Step 7 for (iii) and is absent in the limit surfaces of (ii).
- "Graph on chi >= eta": correct for small tau, by regularity of minimal boundaries in a thin slab. See R3 for the citation.

**Step 8: CORRECT.** The limit set W lies in a bounded slab and has bounded depth, so W is inside U_b' for large b'. It contains the half-balls of radius b/2 centred on the middle line, so U_b' is inside W for small b'. The profile is concave, so dilations about the middle line foliate. At the infimum b* > b of the b' with
W inside U_b', contact points cannot run to the boundary, because near the boundary W lies over a small neighbourhood of the strip of width b. After a translation there is an interior contact, the strong maximum principle gives Gamma_b* inside the surface of the limit, and its foot at |sigma| = b*/2 contradicts the hemisphere
barrier. The case from below is the same for the complement. For d = 2 there is no translation. The averaging over balls of radius tau and the bound C eta^2 tau^(d-2) hold also at the edges E.

**Other steps.** 1, 2, 3, 6, 7, 9 re-read: CORRECT for every minimiser. Step 1 uses uniqueness for {s<a}, which gives inclusion for all minimisers by submodularity. In Step 7, area - A_delta = int(1 - nu_s) >= (1/2) int w^2 holds without the graph property, by the flux of chi d_s. In (iii), e(delta S)/e(S_0) -> 0 is right in both cases (e(b_co) > 0, and
e(b_co) = 0 with some m_i > 0).

## (3) Assumptions and claims
(N) and (F) are in the heading of the theorem, and (i) says that it needs neither. The scope paragraph after the theorem agrees with my "What may be stated". The places that say slightly more, or are unclear, are F2 to F5.

## (4) Credit to Grimaldi-Headrick 2610.33905, against the source (pp. 5 to 7, refs [38] to [41])
Accurate: "We therefore conclude that no HEI can be violated by deforming a light-cone configuration" is in Section 4. The argument (all HRT surfaces on one bulk light cone of vanishing expansion, saturation from balance, focusing, concavity, majorization) is as described. For the majorization property they cite [39,40] = GHHS1 and CFWX. Title, authors, v1 of
24 Oct 2026, proceedings of Strings 2026: correct. Not accurate: "the conclusion is from [GH]". In the same section they list this as a proof given in [38-40] = GHH, GHHS1, CFWX: "A proof that no HEI can be violated by deforming a large class of saturating configurations [38-40]". See F1.
NSV: Section 5.2, last paragraph, says that a cutoff in theta makes all entropies for regions on the light cone the same; Appendix D has g_(-a) = g_(--) = 0 on the surface for the planar AdS4 black hole. Both citations are right. GWMW: title, authors and DOI JHEP01(2021)009 agree with the arXiv page.

## Fixes to make (exact wording)
**F1, snippet line 5.** OLD: "The configurations and the test are from \cite{GHH}, the conclusion is from \cite{GH}, and we claim no novelty for it." NEW: "The configurations and the test are from \cite{GHH}. The conclusion is stated in \cite{GH}, which credits the proof to \cite{GHH,GHHS1,CFWX}, and we claim no novelty for it."
In PAPER_CHANGES item 7. OLD: "Grimaldi and Headrick \cite[Sect.~4]{GH} state it: no holographic" NEW: "Grimaldi and Headrick \cite[Sect.~4]{GH} state it, with credit to \cite{GHH,GHHS1,CFWX}: no holographic".

**F2, PAPER_CHANGES item 2 (abstract).** As written it follows "for other pairs it can fail" and then says that "this first-order test finds no violation", which reads as a contradiction. It also leaves out the class of perturbations and the limit. NEW: "Assuming classical Einstein gravity with the null energy condition, smooth normalisable perturbations, and the first-order rule for the areas at each fixed regulator, we write out
with explicit regulators that no violation of a valid inequality appears at first order around the vacuum when the regulator is removed, for light-cone configurations with Lipschitz data, also if regions share an edge. For pairs $(c,o)$ at which some of these Bell coefficients do not vanish, a positive divergent vacuum term dominates."

**F3, snippet (F).** "The regulated covariant entropy" is not defined, and GWMW stress that HRT areas anchored at a cutoff can violate strong subadditivity, so the definition matters. Add after "is proposed in \cite{GWMW}.": "We do not fix a definition: (F) is a requirement on it, and it includes that the entropies at $\epsilon=0$ are the minimum cuts $S_0^{\tau,\delta}$."

**F4, snippet line 41.** OLD: "Since a valid inequality is not violated in this test, the test gives no evidence" NEW: "Since, under these assumptions and in these limits, a valid inequality is not violated in this test, the test gives no evidence".

**F5, PAPER_CHANGES item 7.** OLD: "What we add is a proof with explicit regulators and a stated order of limits, for outer regions that may share an edge," NEW: "What we add is a proof, under assumptions (N) and (F) of Section~\ref{sec:spacetimes} and for Lipschitz data, with explicit regulators and a stated order of limits, for outer regions that may share an edge,".

## Recommended clauses (the proof is right without them, a reader will ask)
- R1, Step 4, after "the limits are locally area minimising": "and the area measures and the normals converge as well, because the sets are minimising".
- R2, Step 8, after "which is attained after a translation along the strip and passage to a limit": "(contact points stay away from the boundary by the last remark of Step~3)".
- R3, Step 5: \cite{Giusti} treats Euclidean space. Write "by the regularity theory of minimal boundaries, see \cite{Giusti} for the Euclidean case; the metric is smooth on $\{\chi\ge\eta\}$".
- R4, PAPER_CHANGES item 7: the argument of [GH] also uses that the terms without the central region cancel, which is m_i = 0 for all i. OLD: "uses that the coefficients of the terms with the central region sum to zero, which is $e(b_{co})=0$." NEW: "uses that the terms without the central region cancel, and that the coefficients of the terms with it sum to zero. This is $m_i=0$ for all $i$ and $e(b_{co})=0$."
  With this change the next sentence must also change, because $m_B=1$ for $c=A$, $o\ne B$. OLD: "and for the facets of \cite{JC} if $\{c,o\}=\{A,B\}$." NEW: "and for the facets of \cite{JC} if $c$ or $o$ is $A$ or $B$."

Mechanical: the six OLD texts of PAPER_CHANGES each occur once in main.tex, no label of the snippet clashes with the paper, all references resolve, and the four missing citation keys are the four new entries. I did not compile. After F1 to F5 no further reading of the proof is needed. A change to Steps 4, 5 or 8 beyond R1 to R3 needs a new check.
