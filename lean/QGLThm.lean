import QGLGraph
import QGDil

/-! # Theorem L: the statement on inequalities, and sanity checks -/

namespace QGL
open Finset QG QGC QGD

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- **Theorem L.** Let `e ≥ 0` be a valid inequality written without `B`, whose negative regions
containing `A` are of the form `A ∪ Z` with `Z` in one chain `F`. Positive regions and negative
regions without `A` are arbitrary. Then `e - (e(Bell pair AB)/2) I(A:B) ≥ 0` holds for every
graph. -/
theorem theoremL (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F : Set (Finset P)) (hF : IsChain (· ⊆ ·) F)
    (hneg : ∀ X, A ∈ X → e X < 0 → ∃ Z ∈ F, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B := by
  classical
  let ι := {X : Finset P // A ∈ X ∧ B ∉ X}
  haveI : Nonempty ι := ⟨⟨{A}, by simp, by simp [hAB.symm]⟩⟩
  let G : Finset (Finset P) := univ.filter fun Z => Z ∈ F ∧ B ∉ Z
  have hG : (G : Set (Finset P)) ⊆ F := fun Z hZ => by
    simp only [G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hZ
    exact hZ.1
  obtain ⟨N', h1, h2, hY, -⟩ := theoremL_graph N A B hAB (fun i : ι => i.1.erase A)
    (fun i => ⟨Finset.notMem_erase _ _, fun h => i.2.2 (Finset.mem_of_mem_erase h)⟩)
    G (hF.mono hG) (fun Z hZ => (Finset.mem_filter.1 hZ).2.2)
  have key : ∀ X, e X * N'.S X + N.I A B / 2 * (e X * (bell A B).S X) ≤ e X * N.S X := by
    intro X
    by_cases b : B ∈ X
    · simp [hB X b]
    · rw [bell_S hAB]
      by_cases a : A ∈ X
      · simp only [a, b, iff_false, not_true_eq_false, if_false, mul_one]
        rcases le_or_gt 0 (e X) with p | p
        · have := h1 ⟨X, a, b⟩
          simp only [Finset.insert_erase a] at this
          nlinarith
        · obtain ⟨Z, hZ, rfl⟩ := hneg X a p
          have bZ : B ∉ Z := fun h => b (Finset.mem_insert_of_mem h)
          have := h2 Z (by simp [G, hZ, bZ])
          nlinarith
      · simp only [a, b, if_true, mul_zero, add_zero]
        rw [hY X a b]
  have sum := Finset.sum_le_sum fun X (_ : X ∈ (univ : Finset (Finset P))) => key X
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have p := he N'
  unfold QG.val at *
  linarith

/-- An extreme valid inequality, written without `B` and positive on the Bell pair `AB`, is a
positive multiple of `I(A:B) ≥ 0`, or has two incomparable negative regions containing `A`. -/
theorem two_incomparable_negatives (e : Finset P → ℝ) (he : Extreme e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (hpos : 0 < val e (bell A B)) :
    (∃ t : ℝ, 0 < t ∧ ∀ N, val e N = t * N.I A B) ∨
      ∃ X Y : Finset P, (e X < 0 ∧ e Y < 0) ∧ (A ∈ X ∧ A ∈ Y) ∧ ¬ X ⊆ Y ∧ ¬ Y ⊆ X := by
  by_cases h : ∃ X Y : Finset P, (e X < 0 ∧ e Y < 0) ∧ (A ∈ X ∧ A ∈ Y) ∧ ¬ X ⊆ Y ∧ ¬ Y ⊆ X
  · exact .inr h
  · left
    refine extreme_multiple e he A B hAB hpos (theoremL e he.1 A B hAB hB {X | A ∈ X ∧ e X < 0}
      (fun X hX Y hY _ => ?_)
      (fun X a hX => ⟨X, ⟨a, hX⟩, (Finset.insert_eq_self.2 a).symm⟩))
    by_contra hc
    push Not at hc
    exact h ⟨X, Y, ⟨hX.2, hY.2⟩, ⟨hX.1, hY.1⟩, hc.1, hc.2⟩
end

section sanity

/-- `S(02) + S(03) - S(2) - S(3) ≥ 0` (strong subadditivity in the form of weak monotonicity), four
parties, `A = 0`, `B = 1`: the negative regions do not contain `A`. -/
def e₂ (X : Finset (Fin 4)) : ℝ :=
  (if X = {0, 2} then 1 else 0) + (if X = {0, 3} then 1 else 0) - (if X = {2} then 1 else 0)
    - (if X = {3} then 1 else 0)

theorem val_e₂ (N : Network (Fin 4)) :
    val e₂ N = N.S {0, 2} + N.S {0, 3} - N.S {2} - N.S {3} := by
  simp only [QG.val, e₂, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem e₂_valid : Valid e₂ := fun N => by
  obtain ⟨M, hM, e⟩ := N.exists_S {0, 2}
  obtain ⟨K, hK, f⟩ := N.exists_S {0, 3}
  have h := posimod N.w_symm N.w_nonneg M K
  have h1 : N.S {2} ≤ cut N.w (M \ K) := N.S_le fun p => by
    rw [Finset.mem_sdiff, hM p, hK p]; revert p; decide
  have h2 : N.S {3} ≤ cut N.w (K \ M) := N.S_le fun p => by
    rw [Finset.mem_sdiff, hM p, hK p]; revert p; decide
  rw [val_e₂]; linarith

/-- **Monogamy of mutual information** follows from strong subadditivity by Theorem L:
`S(01) + S(02) + S(12) ≥ S(0) + S(1) + S(2) + S(012)` for every graph on four parties
(party `3` is the purifier). -/
theorem monogamy (N : Network (Fin 4)) :
    N.S {0} + N.S {1} + N.S {2} + N.S {0, 1, 2} ≤ N.S {0, 1} + N.S {0, 2} + N.S {1, 2} := by
  have z : ∀ X Y : Finset (Fin 4), 1 ∈ X → 1 ∉ Y → (if X = Y then (1 : ℝ) else 0) = 0 :=
    fun X Y a b => if_neg fun h : X = Y => b (h ▸ a)
  have z' : ∀ X Y : Finset (Fin 4), 0 ∈ X → 0 ∉ Y → (if X = Y then (1 : ℝ) else 0) = 0 :=
    fun X Y a b => if_neg fun h : X = Y => b (h ▸ a)
  have h := theoremL e₂ e₂_valid 0 1 (by decide) (fun X hX => by
      unfold e₂
      rw [z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide)]
      norm_num) ∅ (by simp [IsChain]) (fun X a hX => by
      exfalso
      unfold e₂ at hX
      rw [z' X {2} a (by decide), z' X {3} a (by decide)] at hX
      have p : ∀ Y : Finset (Fin 4), (0 : ℝ) ≤ if X = Y then 1 else 0 := fun Y => by
        split_ifs <;> norm_num
      linarith [p {0, 2}, p {0, 3}]) N
  have b : val e₂ (bell 0 1) = 2 := by
    rw [val_e₂]
    simp only [bell_S (show (0 : Fin 4) ≠ 1 by decide)]
    simp; norm_num
  have c1 : N.S {0, 3} = N.S {1, 2} := by
    rw [← N.S_compl]; congr 1
  have c2 : N.S {3} = N.S {0, 1, 2} := by
    rw [← N.S_compl]; congr 1
  rw [b, val_e₂, c1, c2] at h
  unfold Network.I at h
  linarith
end sanity
end QGL

#print axioms QGL.theoremL_graph
#print axioms QGL.theoremL
#print axioms QGL.two_incomparable_negatives
#print axioms QGL.monogamy
