# Lean: Section 9 (star graphs) and Proposition "dual"
Written 2026-12-22 19:21. Lean 4.35.0, Mathlib 56a0058.

STATUS (22 December 2026, 20:50): QGStar, QGStarTest, QGStarRelease, QGDual and QGDualFacet all compile on a second machine, with the three standard axioms only, and passed the replay with
`leanchecker` (`lean/kaggle_replay/out/qv-qg-leanfarm-2212.log`).

| paper | Lean name (file) | differences |
|---|---|---|
| star graph | QGStar.starGraph | inner vertex none, a leg (possibly 0) to every party |
| coefficients q_J, p_J | QGStar.coef e (insert c J), coef e J | coef e X = e X + e X^c, so any way of writing e is allowed |
| eq. (counts) | QGStar.sum_q, count_o, count_c | none |
| Lemma star | QGStar.lemma_star | none; any functional e |
| eq. (test) | QGStar.PassesTest | y is a function on all parties, only its values on M occur |
| Thm startest (i) | QGStar.startest_nonincreasing, startest_i, valid_passes | "nonincreasing" = AntitoneOn on [0,Y] |
| Thm startest (ii) | QGStar.startest_ii | the two legs belong to two different parties; legs may be 0 |
| remark after it | QGStar.passes_bell, subadditivity_fails | passing forces e(b_co)=0, e(b_ci)=e(b_oi); I(c:o) fails at (c,o) |
| Lemma release | QGStar.release | sum over ordered pairs, so I/4 for I/2 |
| Thm nonsb | QGStar.nonsb, nonsb_valid | e_0 = balanced e, ordered pairs, so 1/4 for 1/2 |
| H_N closed convex cone | QGDual.HEC_closed, HEC_convex | direct proof; polyhedrality [Bao, Prop. 7] is not used |
| (ii) iff every valid e keeps valid without its Bell part | QGDual.removable_iff_valid | not printed in the paper in this form |
| Prop dual | QGDual.dual | facet = QG.Extreme (values on graphs); "multiple" = real factor; full dimension not used |

No wrong statement and no missing hypothesis was found in these items.
Method for Prop dual: every graph reduces to the vertex set of sets of regions; weights above all entropies can be capped,
so H_N is closed by compactness; separation gives a valid e; the valid e normalised on a basis of entropy vectors form a
compact convex set, whose extreme points are facets.
Corollary cor:quant: not attempted (long; needs the set-up of Theorem W).
