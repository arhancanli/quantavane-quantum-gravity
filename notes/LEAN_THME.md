# Theorem E in Lean 4 (lane file; Lean files lean/QGEStep.lean, QGEMax.lean, QGEThm.lean)

STATUS (22 Dec 2026, 16:30): Theorem E is PROVED in Lean, no sorry, no native_decide, standard three axioms (section 4). No step of the paper proof was found wrong.
Open: a fresh reader's check of section 1, and the kernel replay of the three new files.

## 1. What the Lean theorem says, next to the paper statement (QG1_LANE7.md section 1)
Definitions (`Network`, `S`, `I`, `val`, `Valid`, `bell`, `Extreme`) are those of Theorem A, unchanged (LEAN_THMA.md section 1).
```
theorem QGE.theoremE (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F₁ F₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) F₁) (h₂ : IsChain (· ⊆ ·) F₂)
    (hneg : ∀ X, A ∈ X → e X < 0 → ∃ Z ∈ F₁ ∪ F₂, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B
```
| paper | Lean | remark |
|---|---|---|
| e valid (written without B) | `he`, `hB` | |
| e(b_AB) = beta > 0 | not assumed | not needed; the statement is trivial for beta <= 0 |
| F = all Z with AZ a negative region of e, a union of two chains | `hneg`: every negative region CONTAINING A is `insert A Z` with Z in `F₁ ∪ F₂`; `h₁`, `h₂` | without B, "separating" means "contains A" |
| any t, any positive regions, any non-separating regions of either sign | no hypothesis on them | |
| conclusion | same, for every graph N | |

- `theoremE_graph`: for chains F1, F2 there is a graph N' with S'(X) <= S(X) - g for ALL X with A and without B, S'(AZ) >= S(AZ) - g for all Z in F1 u F2 (B not in Z), and
  S'(Y) = S(Y) for ALL Y without A, B. (The paper asks the upper bound only for the positive separating regions.)
- `three_incomparable_separating` (Corollary E2, first sentence): an extreme e, written without B, positive on the Bell pair, is a positive multiple of I(A:B) or has three
  pairwise incomparable negative regions containing A. Nothing is assumed on the other regions.
- `extraction` (general form of Corollary E1): fix any set 𝒵 of regions that contains {A} and the complement of B. If from every graph with I(A:B) > 0 some part 0 < d <= 1 of
  g can be extracted (all separating regions down by at least d g, those in 𝒵 by at most d g, regions without A, B unchanged), then all of g can be extracted from every graph.
Checks: Theorems D and L are derived from `theoremE` in one line each. `e₃_strong`: e = 3S(02)+2S(03)+S(04)-S(023)-S(024)-S(2)-S(3), A = 0, B = 1, has two INCOMPARABLE
separating negatives and two non-separating ones, so neither D nor L applies; validity proved, value 4 on the Bell pair; Theorem E gives e >= 2 I(0:1), an equality there.

## 2. The two points the referee was asked to look at
- **Theorem D's LP for separating regions only.** Confirmed: the Farkas system and `dualC` contain only rows for the chains and for the AX_i, and the regions Y without A, B do
  not enter. The file QGEStep is the proof of `theoremD_graph` with the same rows, and a different end.
- **Closedness.** Avoided, no polyhedral cone is needed. `universal`: every graph can be moved to ONE vertex set, the set of all sets of regions: send v to the set of all X whose
  chosen min cut contains v. No entropy changes (the chosen cuts survive, and merging vertices only removes cuts). Weights larger than M can be replaced by M without changing
  an entropy that is at most M. With M = sum of all S(X) the pairs (weights, x) that realise R_x form a compact set (`adm_compact`), so a largest x exists.
  So the cube normal form need not be part of the fixed set: each step may use its own graph, `universal` brings it back.

## 3. Proof in Lean, step by step
1. QGEStep, `stepE`. K = a min cut of AB with no smaller one inside (`QGW.smallest`, from Theorem W). c, c' = old and new weights on the labels, W = boundary weight.
   `strict`: for a set T of labels without A, B, either c(T) = W(T) = 0 (no vertex of K has a label in T) or W(T) < c(T), because K minus these vertices is a dearer cut.
   `lemS` (Lemma S): so W(T) <= (1-d) c(T) + d c'(T) for some 0 < d <= 1 and all T (`QGW.small`). This is the only thing needed for S'(Y) >= S(Y): pull K out of the cut.
   The graph with inside weights (1-d) c + d c': the coordinate cut H_i gives S'(AX_i) <= S(AX_i) - d g. Every cut for AZ costs the mean of its cost with c, which is
   >= S(AZ), and with c', which is >= S(AZ) - g. So S'(AZ) >= S(AZ) - d g. (The paper's concavity argument, read on one cut.)
2. QGEMax, `extraction`: largest x; if x < g then I'(A:B) = 2(g - x) > 0 because {A} and the complement of B are in 𝒵; one more step gives a larger x.
3. QGEThm: `ext_chain`: a chain stays a chain after adding the empty set and T, written without A; then the sum over the regions as in the earlier theorems.

Where "five" enters: nowhere. Theorem E holds for every number of parties and does not decide CLAIM(5). It is consistent with the known failures, all of which have three pairwise
incomparable separating negatives.

## 4. Compile record
`cd $QG_ROOT/lean && ./full_thmE.sh`, on top of the compiled files for Theorems A, C, D, L and QGWGraph, QGWStar, QGWStep, QGWImprove. It waits its
turn while another Lean process on a QG file runs. Lean 4.35.0, one process, -j2. 0 errors, 0 sorry, no native_decide, no added axiom, no option raised.
The three files were compiled in three separate runs (16:15 to 16:28), not in one clean run, because the Mac was short of memory: lean/full_thmE_20261222.log has the sha256 of every
source and the times. The earlier files are unchanged (same sha256 as in the logs of Theorems L and W).
```
'QGE.theoremE_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGE.theoremE' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGE.three_incomparable_separating' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGE.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'QGE.e₃_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Kernel replay of the new files: NOT done here. Command: `leanchecker QGEStep QGEMax QGEThm` with the LEAN_PATH of check.sh.

## 5. Not formalised (say so when quoting)
- "Facet of the entropy cone = extreme valid inequality"; a rational new graph; the counts of types in Corollary E2 (15 and 100 types for five terminals; families.py).
- Lemma S in its general form (new vertices, arbitrary small changes). Lean has the special case that is used, `lemS`.
- No fresh referee has yet compared section 1 with the paper statement.
