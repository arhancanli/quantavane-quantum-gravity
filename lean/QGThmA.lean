import Mathlib.Data.List.GetD
import QGGraph

/-! # Corollary on valid inequalities, sanity checks, axioms -/

namespace QG
open Finset

section
variable {P : Type} [Fintype P] [DecidableEq P]

/-- The value of the linear functional with coefficients `e` on the entropies of `N`. -/
noncomputable def val (e : Finset P → ℝ) (N : Network P) : ℝ := ∑ X, e X * N.S X

/-- `e ≥ 0` is a valid inequality: it holds for the entropies of every graph. -/
def Valid (e : Finset P → ℝ) : Prop := ∀ N : Network P, 0 ≤ val e N

/-- The Bell pair on `A`, `B`: one edge of weight 1 between them, every other party isolated. -/
def bell (A B : P) : Network P where
  V := P
  w u v := if (u = A ∧ v = B) ∨ (u = B ∧ v = A) then 1 else 0
  w_symm u v := by
    congr 1
    exact propext ⟨fun h => h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩),
      fun h => h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)⟩
  w_nonneg u v := by split_ifs <;> simp
  term := id
  term_inj := Function.injective_id

/-- The Bell pair has entropy 1 exactly on the regions separating `A` from `B`. -/
theorem bell_S {A B : P} (h : A ≠ B) (X : Finset P) :
    (bell A B).S X = if (A ∈ X ↔ B ∈ X) then 0 else 1 := by
  obtain ⟨U, hU, e⟩ := (bell A B).exists_S X
  have hUX : U = X := by ext p; exact hU p
  rw [← e, hUX]
  change cut (fun u v : P => if (u = A ∧ v = B) ∨ (u = B ∧ v = A) then (1 : ℝ) else 0) X = _
  rw [cut_if]
  have t : ∀ u v : P, (if u ∈ X ∧ v ∉ X then (if (u = A ∧ v = B) ∨ (u = B ∧ v = A) then (1 : ℝ)
      else 0) else 0) = (if u = A then (if v = B then (if A ∈ X ∧ B ∉ X then 1 else 0) else 0) else 0)
        + (if u = B then (if v = A then (if B ∈ X ∧ A ∉ X then 1 else 0) else 0) else 0) := by
    intro u v
    by_cases u1 : u = A
    · subst u1
      by_cases v1 : v = B
      · subst v1; simp [h, h.symm]
      · simp [h, v1]
    · by_cases u2 : u = B
      · subst u2
        by_cases v1 : v = A
        · subst v1; simp [h, h.symm]
        · simp [h.symm, v1]
      · simp [u1, u2]
  simp only [t, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  by_cases a : A ∈ X <;> by_cases b : B ∈ X <;> simp [a, b]

theorem three_cover {α : Type} (s : Finset α) (hs : s.card ≤ 3) (a : α) :
    ∃ f : Fin 3 → α, (∀ x ∈ s, ∃ i, f i = x) ∧ ∀ i, f i ∈ s ∨ f i = a := by
  refine ⟨fun i => s.toList.getD i a, fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨n, hn, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
    refine ⟨⟨n, by rw [Finset.length_toList] at hn; omega⟩, ?_⟩
    change s.toList.getD n a = x
    rw [List.getD_eq_getElem _ _ hn]
    exact e
  · by_cases hi : (i : ℕ) < s.toList.length
    · left
      change s.toList.getD i a ∈ s
      rw [List.getD_eq_getElem _ _ hi]
      exact Finset.mem_toList.1 (List.getElem_mem hi)
    · right
      exact List.getD_eq_default _ _ (not_lt.1 hi)

/-- **Corollary of Theorem A.** Let `e ≥ 0` be valid and written without `B`, and suppose that at
most three regions containing `A` have a positive coefficient. Then
`e - (e(Bell pair AB)/2) I(A:B) ≥ 0` holds for every graph. -/
theorem corollaryA (e : Finset P → ℝ) (he : Valid e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0)
    (h3 : (univ.filter fun X : Finset P => A ∈ X ∧ 0 < e X).card ≤ 3) (N : Network P) :
    0 ≤ val e N - val e (bell A B) / 2 * N.I A B := by
  obtain ⟨f, f1, f2⟩ := three_cover _ h3 ({A} : Finset P)
  have fA : ∀ i, A ∈ f i := fun i => by
    rcases f2 i with h | h
    · exact (Finset.mem_filter.1 h).2.1
    · simp [h]
  have fB : ∀ i, B ∉ f i := fun i => by
    rcases f2 i with h | h
    · intro hb
      have := (Finset.mem_filter.1 h).2.2
      rw [hB _ hb] at this
      exact lt_irrefl _ this
    · simp [h, hAB.symm]
  obtain ⟨N', h1, h2, hY, -⟩ := theoremA N A B hAB (fun i => (f i).erase A) (fun i =>
    ⟨Finset.notMem_erase _ _, fun h => fB i (Finset.mem_of_mem_erase h)⟩)
  have key : ∀ X, e X * N'.S X + N.I A B / 2 * (e X * (bell A B).S X) ≤ e X * N.S X := by
    intro X
    by_cases b : B ∈ X
    · simp [hB X b]
    · rw [bell_S hAB]
      by_cases a : A ∈ X
      · simp only [a, b, iff_false, not_true_eq_false, if_false, mul_one]
        have hX : insert A (X.erase A) = X := Finset.insert_erase a
        rcases lt_or_ge 0 (e X) with p | p
        · obtain ⟨i, hi⟩ := f1 X (by simp [a, p])
          have := h1 i
          simp only [hi, hX] at this
          nlinarith
        · have := h2 (X.erase A) (Finset.notMem_erase _ _) (fun h => b (Finset.mem_of_mem_erase h))
          rw [hX] at this
          nlinarith
      · simp only [a, b, if_true, mul_zero, add_zero]
        rw [hY X a b]
  have sum := Finset.sum_le_sum fun X (_ : X ∈ (univ : Finset (Finset P))) => key X
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have p := he N'
  unfold val at *
  linarith

/-- `e` spans an extreme ray of the cone of valid inequalities (equivalently, `e ≥ 0` is a facet of
the entropy cone): it is not a sum of two valid inequalities, except for multiples of itself. -/
def Extreme (e : Finset P → ℝ) : Prop :=
  Valid e ∧ ∀ e₁ e₂ : Finset P → ℝ, Valid e₁ → Valid e₂ → (∀ N, val e N = val e₁ N + val e₂ N) →
    ∃ t : ℝ, ∀ N, val e₁ N = t * val e N

/-- **At least four.** An extreme valid inequality that is positive on the Bell pair `AB` is a
multiple of `I(A:B) ≥ 0`, or has at least four positive regions containing `A`. -/
theorem at_least_four (e : Finset P → ℝ) (he : Extreme e) (A B : P) (hAB : A ≠ B)
    (hB : ∀ X, B ∈ X → e X = 0) (hpos : 0 < val e (bell A B)) :
    (∃ t : ℝ, 0 < t ∧ ∀ N, val e N = t * N.I A B) ∨
      4 ≤ (univ.filter fun X : Finset P => A ∈ X ∧ 0 < e X).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := hcon
  have h3 : (univ.filter fun X : Finset P => A ∈ X ∧ 0 < e X).card ≤ 3 := by omega
  set k := val e (bell A B) / 2 with hk
  have k0 : 0 < k := by positivity
  let e₁ : Finset P → ℝ := fun X => k * ((if X = {A} then 1 else 0) + (if X = {B} then 1 else 0)
    - (if X = {A, B} then 1 else 0))
  have v1 : ∀ N, val e₁ N = k * N.I A B := by
    intro N
    simp only [val, e₁, mul_assoc, ← Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Network.I]
  have v2 : ∀ N, val (fun X => e X - e₁ X) N = val e N - val e₁ N := by
    intro N; simp only [val, sub_mul, Finset.sum_sub_distrib]
  obtain ⟨t, ht⟩ := he.2 e₁ (fun X => e X - e₁ X)
    (fun N => by rw [v1]; exact mul_nonneg k0.le (N.I_nonneg A B))
    (fun N => by rw [v2, v1]; exact corollaryA e he.1 A B hAB hB h3 N)
    (fun N => by rw [v2]; ring)
  have bI : (bell A B).I A B = 2 := by
    unfold Network.I
    rw [bell_S hAB, bell_S hAB, bell_S hAB]
    simp [hAB, hAB.symm]; norm_num
  have tb := ht (bell A B)
  rw [v1, bI] at tb
  have t1 : t = 1 := by
    have : t * val e (bell A B) = 1 * val e (bell A B) := by rw [← tb, hk]; ring
    exact mul_right_cancel₀ hpos.ne' this
  obtain ⟨N, hN⟩ := n1 k k0
  apply hN
  have := ht N
  rw [v1, t1, one_mul] at this
  exact this.symm
end

/-! ## Sanity checks: concrete values, so that the definitions are not vacuous -/
section sanity

/-- Weights of the star: vertices 0, 1, 2 joined to vertex 3 by edges of weight 1. -/
def starW : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![1, 1, 1, 0]]

/-- Three parties 0, 1, 2 joined to one extra vertex 3 by edges of weight 1. -/
def star : Network (Fin 3) where
  V := Fin 4
  w := starW
  w_symm u v := by fin_cases u <;> fin_cases v <;> simp [starW]
  w_nonneg u v := by fin_cases u <;> fin_cases v <;> simp [starW]
  term := Fin.castSucc
  term_inj := Fin.castSucc_injective 3

theorem starW_cut (U : Finset (Fin 4)) : cut starW U =
    (if (0 ∈ U ↔ 3 ∈ U) then 0 else 1) + (if (1 ∈ U ↔ 3 ∈ U) then 0 else 1)
      + (if (2 ∈ U ↔ 3 ∈ U) then 0 else 1) := by
  rw [cut_if]
  simp only [Fin.sum_univ_four]
  by_cases a : (0 : Fin 4) ∈ U <;> by_cases b : (1 : Fin 4) ∈ U <;> by_cases c : (2 : Fin 4) ∈ U <;>
    by_cases d : (3 : Fin 4) ∈ U <;> simp [starW, a, b, c, d]

theorem star_cut_single (x : Fin 3) (U : Finset (Fin 4))
    (hU : ∀ p : Fin 3, p.castSucc ∈ U ↔ p ∈ ({x} : Finset (Fin 3))) :
    cut starW U = if (3 : Fin 4) ∈ U then 2 else 1 := by
  have h0 : (0 : Fin 4) ∈ U ↔ (0 : Fin 3) ∈ ({x} : Finset (Fin 3)) := hU 0
  have h1 : (1 : Fin 4) ∈ U ↔ (1 : Fin 3) ∈ ({x} : Finset (Fin 3)) := hU 1
  have h2 : (2 : Fin 4) ∈ U ↔ (2 : Fin 3) ∈ ({x} : Finset (Fin 3)) := hU 2
  rw [starW_cut]
  simp only [h0, h1, h2]
  by_cases d : (3 : Fin 4) ∈ U <;> fin_cases x <;> simp [d] <;> norm_num

theorem star_S_single (x : Fin 3) : star.S {x} = 1 := by
  apply le_antisymm
  · have hU : ∀ p : Fin 3, p.castSucc ∈ ({x.castSucc} : Finset (Fin 4)) ↔
        p ∈ ({x} : Finset (Fin 3)) := fun p => by simp [(Fin.castSucc_injective 3).eq_iff]
    have h3 : (3 : Fin 4) ∉ ({x.castSucc} : Finset (Fin 4)) := by fin_cases x <;> decide
    have e := star_cut_single x _ hU
    rw [if_neg h3] at e
    exact (star.S_le (X := {x}) (U := ({x.castSucc} : Finset (Fin 4))) hU).trans e.le
  · refine star.le_S fun U' hU' => ?_
    have e := star_cut_single x U' hU'
    refine le_trans ?_ e.ge
    split_ifs <;> norm_num

/-- In the star, `I(0:1) = 1` (so `g = 1/2`): the hypothesis of Theorem A has content. -/
theorem star_I : star.I 0 1 = 1 := by
  have h : star.S {0, 1} = 1 := by
    rw [← star.S_compl]
    have : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
    rw [this]; exact star_S_single 2
  unfold Network.I
  rw [star_S_single, star_S_single, h]; norm_num

/-- Theorem A on the star: there is a graph with `S'(0) = 1/2`, `S'(01) = S'(2) = 1`. -/
example : ∃ N' : Network (Fin 3), N'.S {0} = 1 / 2 ∧ N'.S {2} = 1 ∧ N'.S {0, 1} = 1 := by
  obtain ⟨N', h1, h2, h3, h4⟩ := theoremA star 0 1 (by decide) (fun _ => ∅) (by simp)
  have a := h1 0
  have b := h2 ∅ (by simp) (by simp)
  have c := h3 {2} (by decide) (by decide)
  have i := star_I
  have j : star.S {0, 1} = 1 := by
    unfold Network.I at i
    rw [star_S_single, star_S_single] at i; linarith
  have e : (insert 0 ∅ : Finset (Fin 3)) = {0} := rfl
  rw [e, star_S_single, star_I] at a b
  exact ⟨N', le_antisymm (a.trans (by norm_num)) (le_trans (by norm_num) b),
    by rw [c, star_S_single], by rw [h4, j]⟩

/-- `g` cannot be enlarged: on the Bell pair the conclusion with any `s > g` in place of `g`
is false, because entropies are nonnegative. -/
example (s : ℝ) (hs : (bell (0 : Fin 2) 1).I 0 1 / 2 < s) :
    ¬ ∃ N' : Network (Fin 2), N'.S {0} ≤ (bell (0 : Fin 2) 1).S {0} - s := by
  rintro ⟨N', h⟩
  obtain ⟨U, -, e⟩ := N'.exists_S {0}
  have := cut_nonneg N'.w_nonneg U
  unfold Network.I at hs
  rw [bell_S (by decide), bell_S (by decide), bell_S (by decide)] at hs
  rw [bell_S (by decide)] at h
  simp at hs h
  linarith
end sanity
end QG

#print axioms QG.theoremA
#print axioms QG.corollaryA
#print axioms QG.at_least_four
#print axioms QG.star_I
