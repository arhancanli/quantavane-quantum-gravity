import QGSharpFin

/-! # Three pairwise incomparable negative regions, eleven parties and the purifier (Section 6)

Parties `0, ..., 9` are the set `T`; `A` is `10` and `B` (the purifier) is `11`. The data are those of
`example_three.json`. The cuts and flows are certificates, checked by `decide`. -/

namespace QGS.Three
open Finset QG

def z : Fin 6 → ℕ := ![3, 5, 3, 2, 3, 4]
def b : Fin 3 → ℕ := ![4, 9, 5]
def d : Fin 12 → ℕ := ![5, 5, 4, 3, 7, 5, 5, 7, 2, 7, 0, 0]
def X : Fin 6 → Finset (Fin 12) := ![{2, 3, 4}, {0, 1, 4, 5}, {0, 2, 3, 4, 6}, {6, 7, 8}, {4, 5, 8, 9}, {0, 1, 2, 6, 7, 8, 9}]
def Z : Fin 3 → Finset (Fin 12) := ![{2, 3, 5, 6, 7}, {1, 4, 7, 8, 9}, {0, 1, 3, 5, 9}]
/-- Numbers of the labels `x_q` (the last two: `A` and `B`). -/
def lab : Fin 12 → ℕ := ![38, 34, 37, 5, 23, 18, 44, 40, 56, 48, 63, 0]
/-- Cube edges with their weights, then the edges from the parties `q ∈ T` (vertices `64 + q`) to `x_q`. -/
def E3 : List (Fin 74 × Fin 74 × ℕ) := [
  (0, 1, 1), (0, 2, 1), (0, 4, 1), (0, 16, 2), (0, 32, 1), (1, 5, 1), (2, 34, 1), (4, 36, 1),
  (5, 21, 1), (5, 37, 1), (16, 18, 1), (16, 48, 1), (18, 22, 1), (18, 50, 1), (21, 23, 1),
  (22, 23, 1), (23, 31, 1), (31, 63, 1), (32, 40, 1), (34, 38, 1), (34, 50, 1), (36, 37, 1),
  (36, 38, 1), (36, 44, 1), (37, 39, 1), (38, 39, 1), (39, 55, 2), (40, 44, 1), (40, 56, 1),
  (44, 46, 1), (46, 47, 1), (47, 63, 1), (48, 50, 1), (48, 56, 1), (50, 58, 1), (55, 63, 2),
  (56, 60, 1), (58, 59, 1), (59, 63, 1), (60, 62, 1), (62, 63, 1), (38, 64, 1), (34, 65, 1),
  (37, 66, 1), (5, 67, 1), (23, 68, 1), (18, 69, 1), (44, 70, 1), (40, 71, 1), (56, 72, 1),
  (48, 73, 1)]
def cX3 : Fin 6 → ℕ := ![525768235587093921824, 950909166465396768768, 1724806829420230737952, 8279201611973736267776, 15068469299806420074496, 17853963914577323229184]
def fZ3 : Fin 3 → List ℤ := ![
  [-1, -1, -1, -2, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1,
   -1, -1, -2, -1, 1, -1, -1, -1, -1, -1, -1, -2, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1,
   -1, 1, 1],
  [-1, -1, -1, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1,
   -1, -1, -2, 1, -1, -1, -1, -1, 1, -1, -1, -2, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1,
   -1, -1],
  [-1, -1, -1, -2, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1,
   -1, -1, -2, -1, -1, -1, -1, -1, -1, 1, -1, -2, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1,
   1, 1, -1]]
def cA3 : ℕ := 9223372036854775808
def fA3 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -2, 0, 0,
  -1, -1, -1, 0, 0, -1, -2, -1, -1, -1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0]
def cB3 : ℕ := 1
def fB3 : List ℤ := [
  1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1]
def cAB3 : ℕ := 15962395306644275255
def fAB3 : List ℤ := [
  1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 1, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, -1,
  -1, -1, 0, 0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- The values of `p_k` at the cube vertices `0, 1, 2, ...`, as printed. -/
def p3 : Fin 3 → List ℕ := ![
  [0, 2, 0, 2, 2, 4, 1, 3, 0, 2, 2, 2, 2, 4, 3, 4, 0, 2, 3, 3, 3, 4, 3, 3, 0, 2, 2, 3, 3, 4, 3,
   4, 0, 2, 0, 2, 2, 4, 1, 4, 1, 2, 2, 2, 3, 4, 3, 4, 0, 2, 2, 3, 3, 4, 3, 4, 0, 2, 2, 3, 3, 4,
   3, 4],
  [0, 0, 2, 3, 0, 0, 3, 4, 2, 2, 2, 3, 2, 2, 3, 4, 2, 3, 2, 5, 2, 3, 4, 7, 3, 3, 3, 5, 3, 3, 5,
   7, 4, 4, 5, 4, 4, 3, 4, 4, 5, 4, 5, 6, 4, 4, 4, 6, 6, 6, 5, 6, 6, 6, 5, 7, 7, 7, 7, 7, 7, 7,
   7, 9],
  [0, 1, 3, 3, 1, 2, 2, 2, 0, 1, 3, 3, 1, 2, 2, 3, 1, 1, 3, 3, 1, 2, 2, 2, 0, 1, 3, 3, 0, 2, 3,
   3, 0, 1, 4, 4, 1, 1, 5, 5, 0, 1, 4, 4, 0, 2, 5, 5, 1, 1, 3, 4, 1, 1, 5, 5, 0, 1, 3, 5, 0, 2,
   5, 5]]
def term : Fin 12 → Fin 74 := ![64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 63, 0]

theorem term_inj : Function.Injective term := by decide +kernel

/-- The graph of the example. -/
def G : Network (Fin 12) := net E3 term term_inj

/-- The inequality of the example. -/
def e : Finset (Fin 12) → ℝ := ineqN 10 11 z X d b Z

theorem data_ok : Valid e ∧ val e (bell 10 11) = ((∑ i, z i : ℕ) : ℝ) - ((∑ k, b k : ℕ) : ℝ) :=
  nat_data 10 11 z X d b Z (by decide +kernel) (fun k s => (p3 k).getD (code s) 0)
    (fun q => vert (lab q)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem e_valid : Valid e := data_ok.1

theorem e_bell : val e (bell 10 11) = 2 := by
  rw [data_ok.2, show ∑ i, z i = 20 by decide +kernel, show ∑ k, b k = 18 by decide +kernel]
  norm_num

/-- The inequality is written without `B`. -/
theorem e_B (R : Finset (Fin 12)) (h : 11 ∈ R) : e R = 0 :=
  ineq_B 10 11 (fun i => (z i : ℝ)) X (fun q => (d q : ℝ)) (fun k => (b k : ℝ)) Z (by decide +kernel)
    (by decide +kernel) (by decide +kernel) R h

theorem b_pos : ∀ k, 0 < b k := by decide +kernel

/-- The negative regions are exactly the regions `A Z_k`. -/
theorem e_neg (R : Finset (Fin 12)) : e R < 0 ↔ ∃ k, R = insert 10 (Z k) :=
  ineq_neg 10 11 (fun i => (z i : ℝ)) X (fun q => (d q : ℝ)) (fun k => (b k : ℝ)) Z
    (fun i => Nat.cast_nonneg (z i)) (fun q => Nat.cast_nonneg (d q))
    (fun k => Nat.cast_pos.2 (b_pos k)) (by decide +kernel) R

theorem Z_incomparable : ∀ j k, j ≠ k → ¬ insert 10 (Z j) ⊆ insert 10 (Z k) := by decide +kernel

theorem S_A : G.S {10} = 6 := by
  have h := S_eq E3 term term_inj {10} cA3 fA3 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by norm_num)

theorem S_B : G.S {11} = 6 := by
  have h := S_eq E3 term term_inj {11} cB3 fB3 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by norm_num)

theorem S_AB : G.S {10, 11} = 10 := by
  have h := S_eq E3 term term_inj {10, 11} cAB3 fAB3 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by norm_num)

theorem G_I : G.I 10 11 = 2 := by
  unfold Network.I
  rw [S_A, S_B, S_AB]
  norm_num

/-- Both sides of the inequality are equal on the graph. -/
theorem e_G : val e G = 0 := by
  refine le_antisymm ?_ (e_valid G)
  refine val_nonpos 10 11 z X d b Z G (fun i => cutN E3 (cX3 i)) (fun q => cutN E3 (2 ^ (term q).val))
    ![11, 11, 11] (fun i => S_le_cut E3 term term_inj _ _ (by revert i; decide +kernel))
    (fun q => S_le_cut E3 term term_inj _ _ (by revert q; decide +kernel))
    (fun k => flow_le_S E3 term term_inj _ (fZ3 k) _ (by revert k; decide +kernel)
      (by revert k; decide +kernel) (by revert k; decide +kernel)) (by decide +kernel)

/-- The inequality minus `I(A:B)` (the Bell part) has the value `-2` on the graph. -/
theorem e_strict : val e G - val e (bell 10 11) / 2 * G.I 10 11 = -2 := by
  rw [e_G, e_bell, G_I]
  norm_num

/-- **Three pairwise incomparable negative regions, eleven parties.** (The purifier `B` is
one of the 12 elements of `Fin 12`.) A valid inequality, written without `B`, whose negative regions are
exactly three pairwise incomparable regions containing `A`, and a graph on which it fails after the
Bell part `(e(bell AB)/2) I(A:B)` is subtracted. -/
theorem three_incomparable :
    ∃ (e : Finset (Fin 12) → ℝ) (A B : Fin 12) (Y : Fin 3 → Finset (Fin 12)), A ≠ B ∧ Valid e ∧
      (∀ R, B ∈ R → e R = 0) ∧ (∀ k, A ∈ Y k ∧ B ∉ Y k) ∧ (∀ R, e R < 0 ↔ ∃ k, R = Y k) ∧
      (∀ j k, j ≠ k → ¬ Y j ⊆ Y k) ∧
      ∃ N : Network (Fin 12), val e N - val e (bell A B) / 2 * N.I A B < 0 :=
  ⟨e, 10, 11, fun k => insert 10 (Z k), by decide +kernel, e_valid, e_B, by decide +kernel, e_neg,
    Z_incomparable, G, by rw [e_strict]; norm_num⟩
end QGS.Three

#print axioms QGS.Three.three_incomparable
