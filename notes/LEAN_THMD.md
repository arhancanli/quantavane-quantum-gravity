[Coordinator, 22 Dec 15:3x: the Dilworth corollary is now in Lean, see LEAN_THML.md section 1.]
# Theorem D in Lean 4 (lane file; Lean files lean/QGDChain.lean, QGDGraph.lean, QGDThm.lean; QGDefs.lean belongs to Theorem A)

STATUS (22 Dec 2026, 15:23): Theorem D is PROVED in Lean, no sorry, no native_decide, standard three axioms (section 4).
Open: a fresh reader's check of section 1, and the kernel replay. The Dilworth corollary is NOT in Lean (section 5).

## 1. What the Lean theorem says, next to the paper statement (QG1_LANE4.md section 3)
Definitions are those of Theorem A, unchanged (LEAN_THMA.md section 1).
```
theorem QGD.theoremD (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F₁ F₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) F₁) (h₂ : IsChain (· ⊆ ·) F₂)
    (hneg : ∀ X, e X < 0 → ∃ Z ∈ F₁ ∪ F₂, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B
```
| paper | Lean | remark |
|---|---|---|
| e valid, written without B | `he`, `hB` | as in Theorem C; e(b_AB) > 0 is again not needed |
| no negative region outside {AZ : Z in F} | `hneg` | the empty region (entropy 0) must have coefficient >= 0 |
| F is a union of two chains | F = `F₁ ∪ F₂`, each `IsChain (· ⊆ ·)` (Mathlib: any two members are comparable) | the chains may overlap, be empty or have any length |
| F consists of sets of other terminals | not demanded | Z with B inside is harmless because of `hB`; A inside changes nothing in AZ |
| any number of positive regions, any t | yes | `P` is any finite type |

`theoremD_regions`: the same read on the negative regions themselves: they all contain A and lie in the union of two chains of regions.
`theoremD_graph` (QGDGraph): for any finite nonempty family X_i and chains F1, F2 of regions without B there is a graph N' with S'(AX_i) <= S(AX_i) - g for
all i, S'(AZ) >= S(AZ) - g for ALL Z in F1 u F2 at once, S'(Y) <= S(Y) for Y without A, B, and S'(AB) <= S(AB).

Checks (QGDThm):
- Theorem C is derived from `theoremD` in one line (two one-element chains).
- `e₁_strong`: e = 3S(02)+S(03)+S(04)+S(034)-S(023)-S(024)-S(0234), A = 0, B = 1. Three negative regions, so Theorem C does not apply; chains 23 < 234 and 24.
  Validity proved, value 3 on the Bell pair; Theorem D gives e >= (3/2) I(0:1), an equality on the Bell pair.
- That the factor e(b_AB)/2 cannot be larger is `QGC.factor_sharp`.

## 2. Proof in Lean: what is the same and what differs from section 3 of the lane 4 note
- `fill` appears in recursive form (QGDChain, `tv_peel`, `chain_frac`), which gives (i) to (iii) without a formula. Rows r carry a region X_r and a weight y_r;
  the regions form a chain; h is any function on the vertices whose value at each terminal is the total weight of the regions containing it. Take a row with the
  smallest region and let B be the weight of all others. min(h, B) serves the others (induction), max(h - B, 0) serves the smallest (co-area). The two variations
  add up to that of h exactly. Result: 2 sum y_r S(X_r) <= total variation of h. No sorting and no sums per region are needed; several rows may share a region.
- The step "replace p_{Z_j} by fill_j(P)" is not needed: only the grouped sums P_1, P_2 enter. Each chain gives ONE function P_i on the labels, repaired once.
- The Farkas rows are pairs (Z, cut of the new graph for AZ), Z in the chain. The dual inequality `QGC.dualC` and the four functions of QGCFun are used UNCHANGED, with
  R_i = rows of chain i, S_i = 0 and o_r = out(r) - S(AZ_r). So (K), P_1(x) + P_2(y) <= z(x u y), is used for the grouped sums, as the note says.
- The graph construction is that of `QGC.theoremC_graph` (repeated in QGDGraph with the new rows, because existing files are not changed).
Test before proving: hec6/thmC_lean/chain_step.py, exact fractions, `chain_frac` on 1,500 random graphs with all cuts enumerated: 0 failures; control with regions that
are not a chain: 290 failures of 1,500, so the chain condition does the work.

Where "five" enters: nowhere; the theorem holds for every number of parties and does not decide CLAIM(5). It is consistent with the counterexamples of section 4 of the
note, whose negatives are pairwise incomparable (three or more).

## 3. How to re-run
`cd $QG_ROOT/lean && ./check.sh && ./full_thmC.sh && ./full_thmD.sh` (the first two only if build/ is empty). full_thmD.sh waits up to
6 minutes before each file while another Lean process on a QG file runs, then gives up. Lean 4.35.0, the Mathlib build of LEAN_THMA.md, one process, -j2.

## 4. Compile record
Log with the sha256 of the sources: lean/full_thmD_20261222.log. 0 errors, 0 sorry, no native_decide, no added axiom, no option raised in the QGD files. The files for
Theorems A and C have the sha256 of lean/full_thmC_20261222.log; their compiled versions were reused.
```
'QGD.theoremD_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGD.theoremD' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGD.theoremD_regions' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGD.e₁_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Kernel replay: NOT done here. Command: `leanchecker QGDChain QGDGraph QGDThm` with the LEAN_PATH of check.sh, not on this Mac.

## 5. Not formalised (say so when quoting)
- The Corollary (three pairwise incomparable separated negative regions). It needs Dilworth's theorem for width two. A search of this Mathlib build for "dilworth" finds
  nothing, and none of its antichain lemmas gives a cover by chains, so it does not follow from Mathlib. It needs an own proof (Galvin's induction, remove a maximal
  element, is short for width two). `theoremD_regions` is stated so that such a lemma plugs in directly.
- "Facet of the entropy cone = extreme valid inequality" (as for Theorem A); the counterexamples of section 4 of the note; a rational new graph.
- No fresh referee has yet compared section 1 with the paper statement.
