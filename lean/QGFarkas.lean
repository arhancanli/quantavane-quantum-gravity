import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! # Farkas' lemma for finite systems of real inequalities, by Fourier-Motzkin elimination -/

namespace QG
open Finset

/-- If every number `l i` (`i` with `p i`) is at most every `u j` (`q j`), something lies between. -/
theorem exists_mid {ι : Type} [Fintype ι] (p q : ι → Prop) (l u : ι → ℝ)
    (h : ∀ i j, p i → q j → l i ≤ u j) :
    ∃ x, (∀ i, p i → l i ≤ x) ∧ (∀ j, q j → x ≤ u j) := by
  classical
  by_cases hp : (univ.filter p).Nonempty
  · refine ⟨(univ.filter p).sup' hp l, fun i hi => Finset.le_sup' l (by simp [hi]), fun j hj => ?_⟩
    exact Finset.sup'_le _ _ fun i hi => h i j (by simpa using hi) hj
  · by_cases hq : (univ.filter q).Nonempty
    · refine ⟨(univ.filter q).inf' hq u, fun i hi => ?_, fun j hj => Finset.inf'_le u (by simp [hj])⟩
      exact absurd ⟨i, by simp [hi]⟩ hp
    · exact ⟨0, fun i hi => absurd ⟨i, by simp [hi]⟩ hp, fun i hi => absurd ⟨i, by simp [hi]⟩ hq⟩

theorem fourier_motzkin (n : ℕ) : ∀ (ι : Type) [Fintype ι] (a : ι → Fin n → ℝ) (b : ι → ℝ),
    (∃ x : Fin n → ℝ, ∀ i, b i ≤ ∑ j, a i j * x j) ∨
    (∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * a i j = 0) ∧ 0 < ∑ i, y i * b i) := by
  classical
  induction n with
  | zero =>
    intro ι _ a b
    by_cases h : ∀ i, b i ≤ 0
    · exact Or.inl ⟨fun _ => 0, fun i => by simpa using h i⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine Or.inr ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> simp,
        fun j => j.elim0, by simpa using hi⟩
  | succ n ih =>
    intro ι _ a b
    -- combination of rows attached to the new index set
    let mix : (ι → ℝ) → (ι ⊕ ι × ι) → ℝ := fun f s => match s with
      | .inl i => if a i 0 = 0 then f i else 0
      | .inr (p, q) => if 0 < a p 0 ∧ a q 0 < 0 then (-a q 0) * f p + a p 0 * f q else 0
    rcases ih (ι ⊕ ι × ι) (fun s j => mix (fun i => a i j.succ) s) (mix b) with ⟨x, hx⟩ | ⟨y, y0, hy, hb⟩
    · left
      let R : ι → ℝ := fun i => ∑ j : Fin n, a i j.succ * x j
      obtain ⟨t, ht1, ht2⟩ := exists_mid (fun i => 0 < a i 0) (fun i => a i 0 < 0)
        (fun i => (b i - R i) / a i 0) (fun i => (R i - b i) / (- a i 0)) (by
          intro p q hp hq
          have h := hx (.inr (p, q))
          simp only [mix, hp, hq, and_self, if_true] at h
          have e : ∑ j : Fin n, (-a q 0 * a p j.succ + a p 0 * a q j.succ) * x j
              = (-a q 0) * R p + a p 0 * R q := by
            simp only [R, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e] at h
          rw [div_le_div_iff₀ hp (by linarith)]
          nlinarith)
      refine ⟨Fin.cons t x, fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change b i ≤ a i 0 * t + R i
      rcases lt_trichotomy (a i 0) 0 with h | h | h
      · have := ht2 i h
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      · have := hx (.inl i)
        simp only [mix, h, if_true] at this
        rw [h]; simpa [R] using this
      · have := ht1 i h
        rw [div_le_iff₀ h] at this
        linarith
    · right
      let y1 : ι → ℝ := fun i => (if a i 0 = 0 then y (.inl i) else 0)
        + ((∑ q, if 0 < a i 0 ∧ a q 0 < 0 then y (.inr (i, q)) * (-a q 0) else 0)
        + (∑ p, if 0 < a p 0 ∧ a i 0 < 0 then y (.inr (p, i)) * a p 0 else 0))
      have key : ∀ f : ι → ℝ, ∑ i, y1 i * f i = ∑ s, y s * mix f s := by
        intro f
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [y1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by simp only [mix]; split_ifs <;> simp
        · rw [Finset.sum_comm (f := fun i p => (if 0 < a p 0 ∧ a i 0 < 0 then
            y (.inr (p, i)) * a p 0 else 0) * f i), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [mix]
          split_ifs <;> ring
      refine ⟨y1, fun i => ?_, fun j => ?_, ?_⟩
      · refine add_nonneg (by split_ifs <;> simp [y0]) (add_nonneg ?_ ?_)
        · refine Finset.sum_nonneg fun q _ => ?_
          split_ifs with h
          · exact mul_nonneg (y0 _) (by linarith [h.2])
          · exact le_rfl
        · refine Finset.sum_nonneg fun q _ => ?_
          split_ifs with h
          · exact mul_nonneg (y0 _) (by linarith [h.1])
          · exact le_rfl
      · rw [key]
        refine Fin.cases ?_ (fun j => hy j) j
        refine Finset.sum_eq_zero fun s _ => ?_
        rcases s with i | ⟨p, q⟩
        · simp only [mix]; split_ifs with h <;> simp [h]
        · simp only [mix]; split_ifs <;> ring
      · rw [key]; exact hb

/-- Farkas' lemma: nonnegative variables `x`, constraints `b i ≤ ∑ j, a i j * x j`. -/
theorem farkas {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ) (b : ι → ℝ)
    (h : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ j, ∑ i, y i * a i j ≤ 0) → ∑ i, y i * b i ≤ 0) :
    ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, a i j * x j := by
  classical
  let e := Fintype.equivFin κ
  rcases fourier_motzkin (Fintype.card κ) (ι ⊕ κ)
    (fun s j => match s with
      | .inl i => a i (e.symm j)
      | .inr k => if k = e.symm j then 1 else 0)
    (fun s => match s with
      | .inl i => b i
      | .inr _ => 0) with ⟨x, hx⟩ | ⟨y, y0, hy, hb⟩
  · refine ⟨fun k => x (e k), fun k => ?_, fun i => ?_⟩
    · have := hx (.inr k)
      simp only [ite_mul, one_mul, zero_mul] at this
      rw [Finset.sum_eq_single (e k)] at this
      · simpa using this
      · intro j _ hj
        rw [if_neg]; rintro rfl; simp at hj
      · simp
    · have := hx (.inl i)
      rw [← e.sum_comp] at this
      simpa using this
  · exfalso
    have h1 := h (fun i => y (.inl i)) (fun i => y0 _) (fun k => by
      have := hy (e k)
      rw [Fintype.sum_sum_type] at this
      simp only [Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      linarith [y0 (.inr k)])
    rw [Fintype.sum_sum_type] at hb
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at hb
    linarith
end QG
