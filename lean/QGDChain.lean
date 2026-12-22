import QGCGraph

/-! # Theorem D, part 1: one fractional function serves a whole chain of regions

The function `fill` of the paper (largest region first) is used in its recursive form: cut `h` at
the height `B` = mass of all rows but one with the smallest region. The part below `B` serves the
larger regions, the part above `B` serves the smallest one (`tv_peel`, `chain_frac`). -/

namespace QGD
open Finset QG QGC

section
variable {V : Type} [Fintype V]

theorem tv_nonneg {w : V → V → ℝ} (h0 : ∀ u v, 0 ≤ w u v) (h : V → ℝ) : 0 ≤ tv w h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (h0 _ _) (abs_nonneg _)

theorem peel (a b B : ℝ) :
    |min a B - min b B| + |max (a - B) 0 - max (b - B) 0| = |a - b| := by
  rcases le_total a B with ha | ha <;> rcases le_total b B with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, max_eq_right (by linarith), max_eq_right (by linarith)]
    simp
  · rw [min_eq_left ha, min_eq_right hb, max_eq_right (by linarith), max_eq_left (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right ha, min_eq_left hb, max_eq_left (by linarith), max_eq_right (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right ha, min_eq_right hb, max_eq_left (by linarith), max_eq_left (by linarith)]
    simp

/-- Cutting a function at a height does not change the total variation. -/
theorem tv_peel (w : V → V → ℝ) (h : V → ℝ) (B : ℝ) :
    tv w (fun v => min (h v) B) + tv w (fun v => max (h v - B) 0) = tv w h := by
  simp only [tv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    rw [← mul_add, peel]
end

section
variable {P : Type} [DecidableEq P]

/-- Rows `r` with regions `X r` that form a chain, and weights `y r ≥ 0`. If `h` has at every
terminal the total weight of the regions containing it, then `h` costs at least the weighted sum of
the entropies. -/
theorem chain_frac (N : Network P) {R : Type} (X : R → Finset P)
    (hX : ∀ r s, X r ⊆ X s ∨ X s ⊆ X r) (y : R → ℝ) (y0 : ∀ r, 0 ≤ y r) (n : ℕ) :
    ∀ s : Finset R, s.card = n → ∀ h : N.V → ℝ,
      (∀ q, h (N.term q) = ∑ r ∈ s, y r * (if q ∈ X r then 1 else 0)) →
      2 * ∑ r ∈ s, y r * N.S (X r) ≤ tv N.w h := by
  classical
  induction n with
  | zero =>
    intro s hs h _
    rw [Finset.card_eq_zero.1 hs]
    simpa using tv_nonneg N.w_nonneg h
  | succ n ih =>
    intro s hs h hq
    obtain ⟨r₀, hr, hmin⟩ := Finset.exists_min_image s (fun r => (X r).card)
      (Finset.card_pos.1 (by omega))
    have least : ∀ r ∈ s, X r₀ ⊆ X r := fun r hr' => by
      rcases hX r₀ r with k | k
      · exact k
      · exact (Finset.eq_of_subset_of_card_le k (hmin r hr')).ge
    have split : ∀ f : R → ℝ, ∑ r ∈ s, f r = f r₀ + ∑ r ∈ s.erase r₀, f r := fun f =>
      (Finset.add_sum_erase s f hr).symm
    let B : ℝ := ∑ r ∈ s.erase r₀, y r
    let T : P → ℝ := fun q => ∑ r ∈ s.erase r₀, y r * (if q ∈ X r then 1 else 0)
    have hT : ∀ q, h (N.term q) = y r₀ * (if q ∈ X r₀ then 1 else 0) + T q := fun q => by
      rw [hq q, split]
    have T1 : ∀ q, q ∈ X r₀ → T q = B := fun q k => Finset.sum_congr rfl fun r h' => by
      rw [if_pos (least r (Finset.mem_of_mem_erase h') k), mul_one]
    have T2 : ∀ q, T q ≤ B := fun q => Finset.sum_le_sum fun r _ => by
      split_ifs <;> simp [y0 r]
    have h1 : 2 * (y r₀ * N.S (X r₀)) ≤ tv N.w (fun v => max (h v - B) 0) := by
      refine coarea N.w_symm N.w_nonneg _ _ (y0 r₀) _ fun t t0 tb => N.S_le fun q => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hT q]
      by_cases k : q ∈ X r₀
      · rw [if_pos k, T1 q k]
        exact iff_of_true (le_max_of_le_left (by linarith)) k
      · rw [if_neg k, max_eq_right (by linarith [T2 q])]
        exact iff_of_false (by linarith) k
    have h2 := ih (s.erase r₀) (by rw [Finset.card_erase_of_mem hr]; omega)
      (fun v => min (h v) B) (fun q => by
        change min (h (N.term q)) B = T q
        rw [hT q]
        by_cases k : q ∈ X r₀
        · rw [if_pos k, T1 q k, min_eq_right (by linarith [y0 r₀])]
        · rw [if_neg k, min_eq_left (by linarith [T2 q])]; ring)
    rw [split, ← tv_peel N.w h B]
    linarith

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The same with `ψ` on the labels inside `K` and `O` outside (compare `QGC.frac_K`). -/
theorem frac_K_chain (N : Network P) (K : Finset N.V) (lab : N.V → Q) {R : Type} [Fintype R]
    (X : R → Finset P) (hX : ∀ r s, X r ⊆ X s ∨ X s ⊆ X r) (y : R → ℝ) (y0 : ∀ r, 0 ≤ y r)
    (ψ p : Q → ℝ) (O : N.V → ℝ) (hO : ∀ v ∈ K, O v = p (lab v))
    (hin : ∀ q, N.term q ∈ K → ψ (lab (N.term q)) = ∑ r, y r * (if q ∈ X r then 1 else 0))
    (hout : ∀ q, N.term q ∉ K → O (N.term q) = ∑ r, y r * (if q ∈ X r then 1 else 0)) :
    2 * ∑ r, y r * N.S (X r) ≤ tv (push lab (win N.w K)) ψ
      + 2 * ∑ x, WL N.w K lab x * |ψ x - p x| + tv (wout N.w K) O := by
  let h : N.V → ℝ := fun v => if v ∈ K then ψ (lab v) else O v
  have h1 := chain_frac N X hX y y0 _ univ rfl h (fun q => by
    by_cases k : N.term q ∈ K
    · simp only [h, if_pos k]; exact hin q k
    · simp only [h, if_neg k]; exact hout q k)
  rw [tv_split N.w K, tv_congr_win N.w K (h' := fun v => ψ (lab v)) (fun v hv => by simp [h, hv])]
    at h1
  have h2 := tv_wout (h := h) (O := O) (δ := fun x => |ψ x - p x|) K lab N.w_symm N.w_nonneg
    (fun v hv => by simp [h, hv]) (fun v hv => by simp [h, hv, hO v hv])
  rw [tv_push]
  linarith
end
end QGD
