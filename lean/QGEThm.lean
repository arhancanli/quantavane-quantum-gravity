import QGEStep
import QGEMax
import QGLThm

/-! # Theorem E: regions without `A`, `B` never matter -/

namespace QGE
open Finset QG QGC QGD

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- The members of a chain, written without `A`, together with the two regions `∅` and
`T` = everything but `A`, `B`. -/
def ext (A B : P) (F : Set (Finset P)) (Z : Finset P) : Prop :=
  A ∉ Z ∧ B ∉ Z ∧ (insert A Z = {A} ∨ insert A Z = univ.erase B ∨ ∃ Z₁ ∈ F, insert A Z = insert A Z₁)

theorem ext_chain (A B : P) (F : Set (Finset P)) (hF : IsChain (· ⊆ ·) F) :
    IsChain (· ⊆ ·) {Z | ext A B F Z} := by
  -- the whole space and the single `A` are comparable to everything
  have top : ∀ Z Z' : Finset P, ext A B F Z → ext A B F Z' → insert A Z' = univ.erase B → Z ⊆ Z' := by
    intro Z Z' h h' e x hx
    have : x ∈ insert A Z' := by
      rw [e]; exact Finset.mem_erase.2 ⟨fun k => h.2.1 (k ▸ hx), Finset.mem_univ x⟩
    exact (Finset.mem_insert.1 this).resolve_left fun k => h.1 (k ▸ hx)
  have bot : ∀ Z Z' : Finset P, ext A B F Z → insert A Z = {A} → Z ⊆ Z' := by
    intro Z Z' h e x hx
    have : x ∈ ({A} : Finset P) := e ▸ Finset.mem_insert_of_mem hx
    exact absurd (Finset.mem_singleton.1 this ▸ hx) h.1
  intro Z h Z' h' _
  rcases h.2.2 with e | e | ⟨Z₁, z1, e⟩
  · exact .inl (bot Z Z' h e)
  · exact .inr (top Z' Z h' h e)
  · rcases h'.2.2 with e' | e' | ⟨Z₂, z2, e'⟩
    · exact .inr (bot Z' Z h' e')
    · exact .inl (top Z Z' h h' e')
    · rcases hF.total z1 z2 with k | k
      · left
        refine (Finset.insert_subset_insert_iff h.1).1 ?_
        rw [e, e']
        exact Finset.insert_subset_insert A k
      · right
        refine (Finset.insert_subset_insert_iff h'.1).1 ?_
        rw [e, e']
        exact Finset.insert_subset_insert A k

/-- **Theorem E, graph form.** Let `F₁, F₂` be two chains of regions and `g = I(A:B)/2`. For every
graph `N` there is a graph `N'` with the same parties such that `S'(X) ≤ S(X) - g` for ALL `X`
containing `A` and not `B`, `S'(A Z) ≥ S(A Z) - g` for all `Z ∈ F₁ ∪ F₂` without `B`, and
`S'(Y) = S(Y)` for ALL `Y` without `A`, `B`. -/
theorem theoremE_graph (N : Network P) (A B : P) (hAB : A ≠ B) (F₁ F₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) F₁) (h₂ : IsChain (· ⊆ ·) F₂) :
    ∃ N' : Network P,
      (∀ X, A ∈ X → B ∉ X → N'.S X ≤ N.S X - N.I A B / 2) ∧
      (∀ Z ∈ F₁ ∪ F₂, B ∉ Z → N.S (insert A Z) - N.I A B / 2 ≤ N'.S (insert A Z)) ∧
      ∀ Y, A ∉ Y → B ∉ Y → N'.S Y = N.S Y := by
  classical
  let ι := {X : Finset P // A ∈ X ∧ B ∉ X}
  haveI : Nonempty ι := ⟨⟨{A}, by simp, by simp [hAB.symm]⟩⟩
  let L : Set (Finset P) → Finset (Finset P) := fun F => univ.filter fun Z => ext A B F Z
  have cL : ∀ F, IsChain (· ⊆ ·) F → IsChain (· ⊆ ·) (L F : Set (Finset P)) := fun F hF =>
    (ext_chain A B F hF).mono fun Z hZ => (Finset.mem_filter.1 (Finset.mem_coe.1 hZ)).2
  have bL : ∀ F, ∀ Z ∈ L F, B ∉ Z := fun F Z hZ => (Finset.mem_filter.1 hZ).2.2.1
  let 𝒵 : Set (Finset P) := {X | ∃ Z ∈ L F₁ ∪ L F₂, X = insert A Z}
  have hA : ({A} : Finset P) ∈ 𝒵 := ⟨∅, Finset.mem_union_left _ (Finset.mem_filter.2
    ⟨Finset.mem_univ _, by simp, by simp, .inl (by simp)⟩), by simp⟩
  have eT : insert A ((univ.erase B).erase A) = univ.erase B :=
    Finset.insert_erase (by simp [hAB])
  have hT : univ.erase B ∈ 𝒵 := ⟨(univ.erase B).erase A, Finset.mem_union_left _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp, .inr (.inl eT)⟩), eT.symm⟩
  obtain ⟨N', k1, k2, k3⟩ := extraction A B hAB 𝒵 hA hT (fun M _ => by
    obtain ⟨d, d0, d1, M', m1, m2, m3⟩ := stepE M A B hAB (fun i : ι => i.1.erase A)
      (fun i => ⟨Finset.notMem_erase _ _, fun h => i.2.2 (Finset.mem_of_mem_erase h)⟩)
      (L F₁) (L F₂) (cL F₁ h₁) (cL F₂ h₂) (bL F₁) (bL F₂)
    refine ⟨d, d0, d1, M', fun X a b => ?_, ?_, m3⟩
    · have := m1 ⟨X, a, b⟩
      simpa only [Finset.insert_erase a] using this
    · rintro X ⟨Z, hZ, rfl⟩
      exact m2 Z hZ) N
  refine ⟨N', k1, fun Z hZ hB => k2 _ ⟨Z.erase A, ?_, ?_⟩, k3⟩
  · have e : insert A (Z.erase A) = insert A Z := by
      ext x; by_cases h : x = A <;> simp [h]
    rcases hZ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp,
        fun h => hB (Finset.mem_of_mem_erase h), .inr (.inr ⟨Z, h, e⟩)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp,
        fun h => hB (Finset.mem_of_mem_erase h), .inr (.inr ⟨Z, h, e⟩)⟩)
  · ext x; by_cases h : x = A <;> simp [h]

/-- **Theorem E.** Let `e ≥ 0` be a valid inequality written without `B`, whose negative regions
containing `A` are of the form `A ∪ Z` with `Z` in a union of two chains. Positive regions and
negative regions without `A` are arbitrary. Then `e - (e(Bell pair AB)/2) I(A:B) ≥ 0` holds for
every graph. -/
theorem theoremE (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F₁ F₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) F₁) (h₂ : IsChain (· ⊆ ·) F₂)
    (hneg : ∀ X, A ∈ X → e X < 0 → ∃ Z ∈ F₁ ∪ F₂, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B := by
  classical
  obtain ⟨N', k1, k2, k3⟩ := theoremE_graph N A B hAB F₁ F₂ h₁ h₂
  have key : ∀ X, e X * N'.S X + N.I A B / 2 * (e X * (bell A B).S X) ≤ e X * N.S X := by
    intro X
    by_cases b : B ∈ X
    · simp [hB X b]
    · rw [bell_S hAB]
      by_cases a : A ∈ X
      · simp only [a, b, iff_false, not_true_eq_false, if_false, mul_one]
        rcases le_or_gt 0 (e X) with p | p
        · have := k1 X a b
          nlinarith
        · obtain ⟨Z, hZ, rfl⟩ := hneg X a p
          have := k2 Z hZ fun h => b (Finset.mem_insert_of_mem h)
          nlinarith
      · simp only [a, b, if_true, mul_zero, add_zero]
        rw [k3 X a b]
  have sum := Finset.sum_le_sum fun X (_ : X ∈ (univ : Finset (Finset P))) => key X
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have p := he N'
  unfold QG.val at *
  linarith

/-- **Three pairwise incomparable separating negatives.** An extreme valid inequality, written
without `B` and positive on the Bell pair `AB`, is a positive multiple of `I(A:B) ≥ 0`, or has three
pairwise incomparable negative regions containing `A`. Nothing is assumed on the other regions. -/
theorem three_incomparable_separating (e : Finset P → ℝ) (he : Extreme e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (hpos : 0 < val e (bell A B)) :
    (∃ t : ℝ, 0 < t ∧ ∀ N, val e N = t * N.I A B) ∨
      ∃ X Y Z : Finset P, (A ∈ X ∧ A ∈ Y ∧ A ∈ Z) ∧ (e X < 0 ∧ e Y < 0 ∧ e Z < 0) ∧
        (¬ X ⊆ Y ∧ ¬ Y ⊆ X) ∧ (¬ X ⊆ Z ∧ ¬ Z ⊆ X) ∧ (¬ Y ⊆ Z ∧ ¬ Z ⊆ Y) := by
  classical
  by_cases h : ∃ X Y Z : Finset P, (A ∈ X ∧ A ∈ Y ∧ A ∈ Z) ∧ (e X < 0 ∧ e Y < 0 ∧ e Z < 0) ∧
        (¬ X ⊆ Y ∧ ¬ Y ⊆ X) ∧ (¬ X ⊆ Z ∧ ¬ Z ⊆ X) ∧ (¬ Y ⊆ Z ∧ ¬ Z ⊆ Y)
  · exact .inr h
  · left
    obtain ⟨C, D, hCD, hC, hD⟩ := width_two (univ.filter fun X : Finset P => A ∈ X ∧ e X < 0)
      (fun X hX Y hY Z hZ k => by
        have x := (Finset.mem_filter.1 hX).2
        have y := (Finset.mem_filter.1 hY).2
        have z := (Finset.mem_filter.1 hZ).2
        exact h ⟨X, Y, Z, ⟨x.1, y.1, z.1⟩, ⟨x.2, y.2, z.2⟩, k⟩)
    refine extreme_multiple e he A B hAB hpos (theoremE e he.1 A B hAB hB C D hC hD
      (fun X a hX => ⟨X, ?_, (Finset.insert_eq_self.2 a).symm⟩))
    have : X ∈ C ∪ D := by rw [← hCD]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hX⟩
    exact (Finset.mem_union.1 this).imp id id

/-- Theorem D is a special case. -/
example (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F₁ F₂ : Set (Finset P))
    (h₁ : IsChain (· ⊆ ·) F₁) (h₂ : IsChain (· ⊆ ·) F₂)
    (hneg : ∀ X, e X < 0 → ∃ Z ∈ F₁ ∪ F₂, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B :=
  theoremE e he A B hAB hB F₁ F₂ h₁ h₂ (fun X _ hX => hneg X hX) N

/-- Theorem L is a special case. -/
example (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (F : Set (Finset P)) (hF : IsChain (· ⊆ ·) F)
    (hneg : ∀ X, A ∈ X → e X < 0 → ∃ Z ∈ F, X = insert A Z) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B :=
  theoremE e he A B hAB hB F ∅ hF (by simp [IsChain])
    (fun X a hX => (hneg X a hX).imp fun _ h => ⟨.inl h.1, h.2⟩) N
end

section sanity

/-- `3 S(02) + 2 S(03) + S(04) - S(023) - S(024) - S(2) - S(3) ≥ 0`, parties `0..4`, `A = 0`, `B = 1`:
two INCOMPARABLE negative regions with `A` (so Theorem L does not apply) and two negative regions
without `A` (so Theorems C, D do not apply); value 4 on the Bell pair `01`. -/
def e₃ (X : Finset (Fin 5)) : ℝ :=
  3 * (if X = {0, 2} then 1 else 0) + 2 * (if X = {0, 3} then 1 else 0)
    + (if X = {0, 4} then 1 else 0) - (if X = {0, 2, 3} then 1 else 0)
    - (if X = {0, 2, 4} then 1 else 0) - (if X = {2} then 1 else 0) - (if X = {3} then 1 else 0)

theorem val_e₃ (N : Network (Fin 5)) : val e₃ N = 3 * N.S {0, 2} + 2 * N.S {0, 3} + N.S {0, 4}
    - N.S {0, 2, 3} - N.S {0, 2, 4} - N.S {2} - N.S {3} := by
  simp only [QG.val, e₃, mul_assoc, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem e₃_valid : Valid e₃ := fun N => by
  have h1 := S_union_le N {0, 2} {0, 3}
  have h2 := S_union_le N {0, 2} {0, 4}
  rw [show ({0, 2} ∪ {0, 3} : Finset (Fin 5)) = {0, 2, 3} by decide] at h1
  rw [show ({0, 2} ∪ {0, 4} : Finset (Fin 5)) = {0, 2, 4} by decide] at h2
  obtain ⟨M, hM, e⟩ := N.exists_S {0, 2}
  obtain ⟨K, hK, f⟩ := N.exists_S {0, 3}
  have h := QG.posimod N.w_symm N.w_nonneg M K
  have h3 : N.S {2} ≤ cut N.w (M \ K) := N.S_le fun p => by
    rw [Finset.mem_sdiff, hM p, hK p]; revert p; decide
  have h4 : N.S {3} ≤ cut N.w (K \ M) := N.S_le fun p => by
    rw [Finset.mem_sdiff, hM p, hK p]; revert p; decide
  rw [val_e₃]; linarith

theorem e₃_bell : val e₃ (bell 0 1) = 4 := by
  rw [val_e₃]
  have t : ∀ X : Finset (Fin 5), 0 ∈ X → 1 ∉ X → (bell (0 : Fin 5) 1).S X = 1 := fun X a b => by
    rw [bell_S (by decide)]; simp [a, b]
  have t' : ∀ X : Finset (Fin 5), 0 ∉ X → 1 ∉ X → (bell (0 : Fin 5) 1).S X = 0 := fun X a b => by
    rw [bell_S (by decide)]; simp [a, b]
  rw [t {0, 2} (by decide) (by decide), t {0, 3} (by decide) (by decide),
    t {0, 4} (by decide) (by decide), t {0, 2, 3} (by decide) (by decide),
    t {0, 2, 4} (by decide) (by decide), t' {2} (by decide) (by decide),
    t' {3} (by decide) (by decide)]
  norm_num

/-- Theorem E applied to `e₃`: `e₃ ≥ 2 I(0:1)`, with equality on the Bell pair. -/
theorem e₃_strong (N : Network (Fin 5)) : 2 * N.I 0 1 ≤ 3 * N.S {0, 2} + 2 * N.S {0, 3}
    + N.S {0, 4} - N.S {0, 2, 3} - N.S {0, 2, 4} - N.S {2} - N.S {3} := by
  have z : ∀ X Y : Finset (Fin 5), 1 ∈ X → 1 ∉ Y → (if X = Y then (1 : ℝ) else 0) = 0 :=
    fun X Y a b => if_neg fun h : X = Y => b (h ▸ a)
  have z' : ∀ X Y : Finset (Fin 5), 0 ∈ X → 0 ∉ Y → (if X = Y then (1 : ℝ) else 0) = 0 :=
    fun X Y a b => if_neg fun h : X = Y => b (h ▸ a)
  have h := theoremE e₃ e₃_valid 0 1 (by decide) (fun X hX => by
      unfold e₃
      rw [z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide),
        z X _ hX (by decide), z X _ hX (by decide), z X _ hX (by decide)]
      norm_num) {{2, 3}} {{2, 4}} IsChain.singleton IsChain.singleton (fun X a hX => by
      by_contra hc
      push Not at hc
      unfold e₃ at hX
      rw [if_neg (hc {2, 3} (by simp)), if_neg (hc {2, 4} (by simp)), z' X {2} a (by decide),
        z' X {3} a (by decide)] at hX
      have p : ∀ Y : Finset (Fin 5), (0 : ℝ) ≤ if X = Y then 1 else 0 := fun Y => by
        split_ifs <;> norm_num
      linarith [p {0, 2}, p {0, 3}, p {0, 4}]) N
  rw [e₃_bell, val_e₃] at h
  linarith
end sanity
end QGE

#print axioms QGE.theoremE_graph
#print axioms QGE.theoremE
#print axioms QGE.three_incomparable_separating
#print axioms QGE.extraction
#print axioms QGE.e₃_strong
