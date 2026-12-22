import QGDGraph
import QGCCheck

/-! # Theorem D: the statement on inequalities, and sanity checks -/

namespace QGD
open Finset QG QGC

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- **Theorem D.** Let `e ≥ 0` be a valid inequality written without `B`, whose negative regions
are all of the form `A ∪ Z` with `Z` in a family that is a union of two chains `F₁`, `F₂` (any
number of positive regions). Then `e - (e(Bell pair AB)/2) I(A:B) ≥ 0` holds for every graph. -/
theorem theoremD (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F₁ F₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) F₁) (h₂ : IsChain (· ⊆ ·) F₂)
    (hneg : ∀ X, e X < 0 → ∃ Z ∈ F₁ ∪ F₂, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B := by
  classical
  let ι := {X : Finset P // A ∈ X ∧ B ∉ X}
  haveI : Nonempty ι := ⟨⟨{A}, by simp, by simp [hAB.symm]⟩⟩
  let G : Set (Finset P) → Finset (Finset P) := fun F => univ.filter fun Z => Z ∈ F ∧ B ∉ Z
  have hG : ∀ F, (G F : Set (Finset P)) ⊆ F := fun F Z hZ => by
    simp only [G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hZ
    exact hZ.1
  obtain ⟨N', h1, h2, hY, -⟩ := theoremD_graph N A B hAB (fun i : ι => i.1.erase A)
    (fun i => ⟨Finset.notMem_erase _ _, fun h => i.2.2 (Finset.mem_of_mem_erase h)⟩)
    (G F₁) (G F₂) (h₁.mono (hG F₁)) (h₂.mono (hG F₂))
    (fun Z hZ => (Finset.mem_filter.1 hZ).2.2) (fun Z hZ => (Finset.mem_filter.1 hZ).2.2)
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
        · obtain ⟨Z, hZ, rfl⟩ := hneg X p
          have bZ : B ∉ Z := fun h => b (Finset.mem_insert_of_mem h)
          have := h2 Z (by
            rcases hZ with k | k
            · exact Finset.mem_union_left _ (by simp [G, k, bZ])
            · exact Finset.mem_union_right _ (by simp [G, k, bZ]))
          nlinarith
      · simp only [a, b, if_true, mul_zero, add_zero]
        have p : 0 ≤ e X := by
          by_contra hc
          obtain ⟨Z, -, h⟩ := hneg X (not_le.1 hc)
          exact a (h ▸ Finset.mem_insert_self _ _)
        exact mul_le_mul_of_nonneg_left (hY X a b) p
  have sum := Finset.sum_le_sum fun X (_ : X ∈ (univ : Finset (Finset P))) => key X
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have p := he N'
  unfold QG.val at *
  linarith

/-- The same, read on the negative regions themselves: they all contain `A` and are covered by two
chains of regions. -/
theorem theoremD_regions (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (hA : ∀ X, e X < 0 → A ∈ X) (C₁ C₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) C₁) (h₂ : IsChain (· ⊆ ·) C₂) (hC : {X | e X < 0} ⊆ C₁ ∪ C₂)
    (N : Network P) : 0 ≤ val e N - val e (bell A B) / 2 * N.I A B :=
  theoremD e he A B hAB hB C₁ C₂ h₁ h₂
    (fun X hX => ⟨X, hC hX, (Finset.insert_eq_self.2 (hA X hX)).symm⟩) N

/-- Theorem C is the case of two one-element chains. -/
example (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (Z₁ Z₂ : Finset P)
    (hneg : ∀ X, e X < 0 → X = insert A Z₁ ∨ X = insert A Z₂) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B :=
  theoremD e he A B hAB hB {Z₁} {Z₂} (IsChain.singleton) (IsChain.singleton)
    (fun X hX => (hneg X hX).elim (fun h => ⟨Z₁, .inl rfl, h⟩) (fun h => ⟨Z₂, .inr rfl, h⟩)) N
end

section sanity

/-- `3 S(02) + S(03) + S(04) + S(034) - S(023) - S(024) - S(0234) ≥ 0`, parties `0..4`, `A = 0`,
`B = 1`: three negative regions (so Theorem C does not apply), covered by the chains
`23 ⊂ 234` and `24`; value 3 on the Bell pair `01`. -/
def e₁ (X : Finset (Fin 5)) : ℝ :=
  3 * (if X = {0, 2} then 1 else 0) + (if X = {0, 3} then 1 else 0) + (if X = {0, 4} then 1 else 0)
    + (if X = {0, 3, 4} then 1 else 0) - (if X = {0, 2, 3} then 1 else 0)
    - (if X = {0, 2, 4} then 1 else 0) - (if X = {0, 2, 3, 4} then 1 else 0)

theorem val_e₁ (N : Network (Fin 5)) : val e₁ N = 3 * N.S {0, 2} + N.S {0, 3} + N.S {0, 4}
    + N.S {0, 3, 4} - N.S {0, 2, 3} - N.S {0, 2, 4} - N.S {0, 2, 3, 4} := by
  simp only [QG.val, e₁, mul_assoc, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem e₁_valid : Valid e₁ := fun N => by
  have h1 := S_union_le N {0, 2} {0, 3}
  have h2 := S_union_le N {0, 2} {0, 4}
  have h3 := S_union_le N {0, 2} {0, 3, 4}
  rw [show ({0, 2} ∪ {0, 3} : Finset (Fin 5)) = {0, 2, 3} by decide] at h1
  rw [show ({0, 2} ∪ {0, 4} : Finset (Fin 5)) = {0, 2, 4} by decide] at h2
  rw [show ({0, 2} ∪ {0, 3, 4} : Finset (Fin 5)) = {0, 2, 3, 4} by decide] at h3
  rw [val_e₁]; linarith

theorem e₁_bell : val e₁ (bell 0 1) = 3 := by
  rw [val_e₁]
  have t : ∀ X : Finset (Fin 5), 0 ∈ X → 1 ∉ X → (bell (0 : Fin 5) 1).S X = 1 := fun X a b => by
    rw [bell_S (by decide)]; simp [a, b]
  rw [t _ (by decide) (by decide), t _ (by decide) (by decide), t _ (by decide) (by decide),
    t _ (by decide) (by decide), t _ (by decide) (by decide), t _ (by decide) (by decide),
    t _ (by decide) (by decide)]
  norm_num

/-- Theorem D applied to `e₁`: `e₁ ≥ (3/2) I(0:1)`, with equality on the Bell pair. -/
theorem e₁_strong (N : Network (Fin 5)) : 3 / 2 * N.I 0 1 ≤ 3 * N.S {0, 2} + N.S {0, 3}
    + N.S {0, 4} + N.S {0, 3, 4} - N.S {0, 2, 3} - N.S {0, 2, 4} - N.S {0, 2, 3, 4} := by
  have z : ∀ X Y : Finset (Fin 5), 1 ∈ X → 1 ∉ Y → (if X = Y then (1 : ℝ) else 0) = 0 :=
    fun X Y a b => if_neg fun h : X = Y => b (h ▸ a)
  have ch : IsChain (· ⊆ ·) ({{2, 3}, {2, 3, 4}} : Set (Finset (Fin 5))) :=
    IsChain.pair (by decide)
  have h := theoremD e₁ e₁_valid 0 1 (by decide) (fun X hX => by
      unfold e₁
      rw [z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide),
        z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide)]
      norm_num) {{2, 3}, {2, 3, 4}} {{2, 4}} ch IsChain.singleton (fun X hX => by
      by_contra hc
      push Not at hc
      unfold e₁ at hX
      rw [if_neg (hc {2, 3} (by simp)), if_neg (hc {2, 4} (by simp)),
        if_neg (hc {2, 3, 4} (by simp))] at hX
      have p : ∀ Y : Finset (Fin 5), (0 : ℝ) ≤ if X = Y then 1 else 0 := fun Y => by
        split_ifs <;> norm_num
      linarith [p {0, 2}, p {0, 3}, p {0, 4}, p {0, 3, 4}]) N
  rw [e₁_bell, val_e₁] at h
  linarith
end sanity
end QGD

#print axioms QGD.theoremD_graph
#print axioms QGD.theoremD
#print axioms QGD.theoremD_regions
#print axioms QGD.e₁_strong
