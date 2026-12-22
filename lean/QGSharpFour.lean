import QGSharpFin

/-! # Four pairwise incomparable negative regions, nine parties and the purifier (Section 6)

Parties `0, ..., 7` are the set `T`; `A` is `8` and `B` (the purifier) is `9`. The data are those of
`example_four.json`. The cuts and flows are certificates, checked by `decide`. -/

namespace QGS.Four
open Finset QG

def z : Fin 4 → ℕ := ![4, 3, 3, 4]
def b : Fin 4 → ℕ := ![2, 5, 3, 2]
def d : Fin 10 → ℕ := ![4, 4, 0, 4, 0, 4, 4, 1, 0, 0]
def X : Fin 4 → Finset (Fin 10) := ![{1, 2, 3}, {1, 4, 5}, {0, 2, 4, 6}, {1, 6, 7}]
def Z : Fin 4 → Finset (Fin 10) := ![{0, 4, 6, 7}, {1, 3, 5, 6}, {0, 2, 3, 7}, {0, 2, 4, 5}]
/-- Numbers of the labels `x_q` (the last two: `A` and `B`). -/
def lab : Fin 10 → ℕ := ![4, 11, 5, 1, 6, 2, 12, 8, 15, 0]
/-- Cube edges with their weights, then the edges from the parties `q ∈ T` (vertices `16 + q`) to `x_q`. -/
def E4 : List (Fin 24 × Fin 24 × ℕ) := [
  (0, 1, 1), (0, 2, 1), (0, 4, 2), (0, 8, 1), (1, 3, 1), (1, 5, 1), (2, 3, 1), (2, 6, 1),
  (3, 7, 1), (3, 11, 1), (4, 5, 1), (4, 6, 1), (4, 12, 1), (5, 7, 1), (6, 7, 1), (7, 15, 3),
  (8, 9, 1), (8, 12, 1), (9, 11, 1), (11, 15, 1), (12, 13, 1), (13, 15, 1), (4, 16, 1),
  (11, 17, 1), (5, 18, 1), (1, 19, 1), (6, 20, 1), (2, 21, 1), (12, 22, 1), (8, 23, 1)]
def cX4 : Fin 4 → ℕ := ![952490, 3311820, 5615856, 12761856]
def fZ4 : Fin 4 → List ℤ := ![
  [-1, -1, -2, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -3, 1, -1, 1, -1, -1, -1, -1, 1,
   1, 1, -1, 1, -1, -1],
  [-1, -1, -2, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -3, -1, -1, -1, -1, -1, -1, 1, -1,
   1, -1, 1, -1, -1, 1],
  [-1, -1, -2, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -3, -1, 1, -1, -1, -1, -1, -1, 1,
   -1, -1, 1, 1, 1, -1],
  [-1, -1, -2, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -3, -1, -1, -1, -1, -1, -1, -1, 1,
   -1, 1, -1, -1, 1, 1]]
def cA4 : ℕ := 32768
def fA4 : List ℤ := [
  -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, -1, -1, -3, 0, 0, 0, -1, -1, -1, 0, 1, 1, 0, 1, 0,
  1, 0]
def cB4 : ℕ := 1
def fB4 : List ℤ := [
  1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1]
def cAB4 : ℕ := 48127
def fAB4 : List ℤ := [
  1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- The values of `p_k` at the cube vertices `0, 1, 2, ...`, as printed. -/
def p4 : Fin 4 → List ℕ := ![
  [0, 0, 0, 1, 1, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2],
  [0, 1, 1, 1, 0, 0, 0, 1, 0, 2, 1, 5, 2, 2, 2, 5],
  [0, 3, 0, 2, 1, 3, 0, 3, 2, 2, 2, 2, 1, 3, 2, 3],
  [0, 0, 2, 1, 1, 2, 2, 2, 0, 1, 1, 1, 0, 2, 2, 2]]
def term : Fin 10 → Fin 24 := ![16, 17, 18, 19, 20, 21, 22, 23, 15, 0]

theorem term_inj : Function.Injective term := by decide +kernel

/-- The graph of the example. -/
def G : Network (Fin 10) := net E4 term term_inj

/-- The inequality of the example. -/
def e : Finset (Fin 10) → ℝ := ineqN 8 9 z X d b Z

theorem data_ok : Valid e ∧ val e (bell 8 9) = ((∑ i, z i : ℕ) : ℝ) - ((∑ k, b k : ℕ) : ℝ) :=
  nat_data 8 9 z X d b Z (by decide +kernel) (fun k s => (p4 k).getD (code s) 0)
    (fun q => vert (lab q)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e_valid : Valid e := data_ok.1

theorem e_bell : val e (bell 8 9) = 2 := by
  rw [data_ok.2, show ∑ i, z i = 14 by decide +kernel, show ∑ k, b k = 12 by decide +kernel]
  norm_num

/-- The inequality is written without `B`. -/
theorem e_B (R : Finset (Fin 10)) (h : 9 ∈ R) : e R = 0 :=
  ineq_B 8 9 (fun i => (z i : ℝ)) X (fun q => (d q : ℝ)) (fun k => (b k : ℝ)) Z (by decide +kernel)
    (by decide +kernel) (by decide +kernel) R h

theorem b_pos : ∀ k, 0 < b k := by decide +kernel

/-- The negative regions are exactly the regions `A Z_k`. -/
theorem e_neg (R : Finset (Fin 10)) : e R < 0 ↔ ∃ k, R = insert 8 (Z k) :=
  ineq_neg 8 9 (fun i => (z i : ℝ)) X (fun q => (d q : ℝ)) (fun k => (b k : ℝ)) Z
    (fun i => Nat.cast_nonneg (z i)) (fun q => Nat.cast_nonneg (d q))
    (fun k => Nat.cast_pos.2 (b_pos k)) (by decide +kernel) R

theorem Z_incomparable : ∀ j k, j ≠ k → ¬ insert 8 (Z j) ⊆ insert 8 (Z k) := by decide +kernel

theorem S_A : G.S {8} = 5 := by
  have h := S_eq E4 term term_inj {8} cA4 fA4 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by norm_num)

theorem S_B : G.S {9} = 5 := by
  have h := S_eq E4 term term_inj {9} cB4 fB4 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by norm_num)

theorem S_AB : G.S {8, 9} = 8 := by
  have h := S_eq E4 term term_inj {8, 9} cAB4 fAB4 8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by norm_num)

theorem G_I : G.I 8 9 = 2 := by
  unfold Network.I
  rw [S_A, S_B, S_AB]
  norm_num

/-- Both sides of the inequality are equal on the graph. -/
theorem e_G : val e G = 0 := by
  refine le_antisymm ?_ (e_valid G)
  refine val_nonpos 8 9 z X d b Z G (fun i => cutN E4 (cX4 i)) (fun q => cutN E4 (2 ^ (term q).val))
    ![9, 9, 9, 9] (fun i => S_le_cut E4 term term_inj _ _ (by revert i; decide +kernel))
    (fun q => S_le_cut E4 term term_inj _ _ (by revert q; decide +kernel))
    (fun k => flow_le_S E4 term term_inj _ (fZ4 k) _ (by revert k; decide +kernel)
      (by revert k; decide +kernel) (by revert k; decide +kernel)) (by decide +kernel)

/-- The inequality minus `I(A:B)` (the Bell part) has the value `-2` on the graph. -/
theorem e_strict : val e G - val e (bell 8 9) / 2 * G.I 8 9 = -2 := by
  rw [e_G, e_bell, G_I]
  norm_num

/-- **Four pairwise incomparable negative regions, nine parties.** (The purifier `B` is
one of the 10 elements of `Fin 10`.) A valid inequality, written without `B`, whose negative regions are
exactly four pairwise incomparable regions containing `A`, and a graph on which it fails after the
Bell part `(e(bell AB)/2) I(A:B)` is subtracted. -/
theorem four_incomparable :
    ∃ (e : Finset (Fin 10) → ℝ) (A B : Fin 10) (Y : Fin 4 → Finset (Fin 10)), A ≠ B ∧ Valid e ∧
      (∀ R, B ∈ R → e R = 0) ∧ (∀ k, A ∈ Y k ∧ B ∉ Y k) ∧ (∀ R, e R < 0 ↔ ∃ k, R = Y k) ∧
      (∀ j k, j ≠ k → ¬ Y j ⊆ Y k) ∧
      ∃ N : Network (Fin 10), val e N - val e (bell A B) / 2 * N.I A B < 0 :=
  ⟨e, 8, 9, fun k => insert 8 (Z k), by decide +kernel, e_valid, e_B, by decide +kernel, e_neg,
    Z_incomparable, G, by rw [e_strict]; norm_num⟩
end QGS.Four

#print axioms QGS.Four.four_incomparable
