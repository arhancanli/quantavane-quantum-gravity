import QGCGraph
import QGThmA

/-! # The proposition behind the examples of Section 6 (`prop:data`)

A region `A X_i`, a region `A Z_k` and a single party `q` get the coefficients `z i`, `- b k`, `d q`.
If functions `p k` on the cube `{0,1}^ι` (here: `Finset ι`) with values in `[0, b k]` change together
by at most `z i` along every edge of direction `i`, the resulting inequality is valid. -/

namespace QGS
open Finset QG QGC

section cube
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem lip_sub (z : ι → ℝ) (p : κ → Finset ι → ℝ)
    (lip : ∀ i s, i ∉ s → ∑ k, |p k (insert i s) - p k s| ≤ z i) (s t : Finset ι)
    (h : Disjoint s t) : ∑ k, |p k (s ∪ t) - p k s| ≤ ∑ i ∈ t, z i := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.disjoint_insert_right] at h
    have h1 := lip i (s ∪ t) (by simp [h.1, hi])
    have h2 := ih h.2
    rw [Finset.sum_insert hi, Finset.union_insert]
    have h3 : ∑ k, |p k (insert i (s ∪ t)) - p k s| ≤
        ∑ k, |p k (insert i (s ∪ t)) - p k (s ∪ t)| + ∑ k, |p k (s ∪ t) - p k s| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => abs_sub_le _ _ _
    linarith

/-- The Lipschitz condition along edges gives it for all pairs of labels. -/
theorem lip_all (z : ι → ℝ) (p : κ → Finset ι → ℝ)
    (lip : ∀ i s, i ∉ s → ∑ k, |p k (insert i s) - p k s| ≤ z i) (x y : Finset ι) :
    ∑ k, |p k x - p k y| ≤
      ∑ i, z i * |(if i ∈ x then (1 : ℝ) else 0) - (if i ∈ y then 1 else 0)| := by
  have a := lip_sub z p lip (x ∩ y) (x \ y) (Finset.disjoint_left.2 fun i h h' =>
    (Finset.mem_sdiff.1 h').2 (Finset.mem_inter.1 h).2)
  have b := lip_sub z p lip (x ∩ y) (y \ x) (Finset.disjoint_left.2 fun i h h' =>
    (Finset.mem_sdiff.1 h').2 (Finset.mem_inter.1 h).1)
  have ex : x ∩ y ∪ x \ y = x := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have ey : x ∩ y ∪ y \ x = y := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [ex] at a
  rw [ey] at b
  have c : ∑ k, |p k x - p k y| ≤
      ∑ k, |p k x - p k (x ∩ y)| + ∑ k, |p k y - p k (x ∩ y)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := abs_sub_le (p k x) (p k (x ∩ y)) (p k y)
    rwa [abs_sub_comm (p k (x ∩ y))] at h
  have e : ∀ i, z i * |(if i ∈ x then (1 : ℝ) else 0) - (if i ∈ y then 1 else 0)| =
      (if i ∈ x \ y then z i else 0) + (if i ∈ y \ x then z i else 0) := fun i => by
    by_cases h1 : i ∈ x <;> by_cases h2 : i ∈ y <;> simp [h1, h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  linarith

theorem clamp_lip (b s t : ℝ) : |max (min s b) 0 - max (min t b) 0| ≤ |s - t| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_min_sub_min_le_max s b t b
  simpa using h
end cube

section graph
variable {V : Type} [Fintype V]

/-- Total variation is linear in the (non-negative) combination of differences. -/
theorem tv_lin (w : V → V → ℝ) {I : Type} [Fintype I] (c : I → ℝ) (h : I → V → ℝ) :
    ∑ u, ∑ v, w u v * ∑ i, c i * |h i u - h i v| = ∑ i, c i * tv w (h i) := by
  simp only [tv, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  rw [Finset.sum_comm]
  have h1 : ∀ u, (∑ v, ∑ i, w u v * (c i * |h i u - h i v|)) =
      ∑ i, ∑ v, c i * (w u v * |h i u - h i v|) := fun u => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
end graph

section
variable {P ι κ : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The inequality for arbitrary labels `x q` of the parties and arbitrary regions `Y k`. -/
theorem data_ineq (z : ι → ℝ) (b : κ → ℝ) (p : κ → Finset ι → ℝ)
    (hp : ∀ k s, 0 ≤ p k s ∧ p k s ≤ b k)
    (lip : ∀ i s, i ∉ s → ∑ k, |p k (insert i s) - p k s| ≤ z i)
    (x : P → Finset ι) (Y : κ → Finset P) (N : Network P) :
    ∑ k, b k * N.S (Y k) ≤ ∑ i, z i * N.S (univ.filter fun q => i ∈ x q)
      + ∑ q, (∑ k, if q ∈ Y k then b k - p k (x q) else p k (x q)) * N.S {q} := by
  classical
  choose U hU eU using fun i => N.exists_S (univ.filter fun q => i ∈ x q)
  choose C hC eC using fun q : P => N.exists_S {q}
  let lam : N.V → Finset ι := fun v => univ.filter fun i => v ∈ U i
  have hlam : ∀ q, lam (N.term q) = x q := fun q => by
    ext i
    simp only [lam, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hU i q]
    simp
  let a : κ → P → ℝ := fun k q => if q ∈ Y k then b k - p k (x q) else p k (x q)
  let g : κ → P → ℝ := fun k q => if q ∈ Y k then b k - p k (x q) else -p k (x q)
  have habs : ∀ k q, |g k q| = a k q := fun k q => by
    by_cases h : q ∈ Y k
    · simp only [g, a, if_pos h]
      exact abs_of_nonneg (by linarith [(hp k (x q)).2])
    · simp only [g, a, if_neg h]
      rw [abs_neg]
      exact abs_of_nonneg (hp k (x q)).1
  let f : κ → N.V → ℝ := fun k v => p k (lam v) + ∑ q, g k q * ind (C q) v
  have hind : ∀ q q', ind (C q') (N.term q) = if q' = q then 1 else 0 := fun q q' => by
    have e : N.term q ∈ C q' ↔ q' = q := by
      rw [hC q' q, Finset.mem_singleton]
      exact eq_comm
    unfold ind
    simp only [e]
  have hf : ∀ k q, f k (N.term q) = if q ∈ Y k then b k else 0 := fun k q => by
    simp only [f, hlam, hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, g]
    by_cases h : q ∈ Y k
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring
  let F : κ → N.V → ℝ := fun k v => max (min (f k v) (b k)) 0
  have hb : ∀ k, 0 ≤ b k := fun k => (hp k ∅).1.trans (hp k ∅).2
  have key : ∀ k, 2 * (b k * N.S (Y k)) ≤ tv N.w (F k) := fun k => by
    refine coarea N.w_symm N.w_nonneg _ _ (hb k) _ fun t t0 tb => N.S_le fun q => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, hf]
    by_cases h : q ∈ Y k
    · rw [if_pos h, min_self]
      exact iff_of_true (le_max_of_le_left tb) h
    · rw [if_neg h, min_eq_left (hb k), max_self]
      exact iff_of_false (not_le.2 t0) h
  have point : ∀ u v, ∑ k, 1 * |F k u - F k v| ≤
      ∑ i, z i * |ind (U i) u - ind (U i) v|
        + ∑ q, (∑ k, a k q) * |ind (C q) u - ind (C q) v| := fun u v => by
    have h1 : ∀ k, 1 * |F k u - F k v| ≤ |p k (lam u) - p k (lam v)|
        + ∑ q, a k q * |ind (C q) u - ind (C q) v| := fun k => by
      rw [one_mul]
      refine (clamp_lip _ _ _).trans ?_
      have e : f k u - f k v = (p k (lam u) - p k (lam v))
          + ∑ q, g k q * (ind (C q) u - ind (C q) v) := by
        simp only [f, mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, habs]
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ((lip_all z p lip _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [lam, ind]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  have total : ∑ k, 1 * tv N.w (F k) ≤
      ∑ i, z i * tv N.w (ind (U i)) + ∑ q, (∑ k, a k q) * tv N.w (ind (C q)) := by
    rw [← tv_lin N.w, ← tv_lin N.w, ← tv_lin N.w, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (point u v) (N.w_nonneg u v)
  have low := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => key k
  rw [← Finset.mul_sum] at low
  simp only [one_mul, tv_ind N.w_symm, eU, eC] at total
  have r1 : ∑ i, z i * (2 * N.S (univ.filter fun q => i ∈ x q)) =
      2 * ∑ i, z i * N.S (univ.filter fun q => i ∈ x q) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have r2 : ∑ q, (∑ k, a k q) * (2 * N.S {q}) = 2 * ∑ q, (∑ k, a k q) * N.S {q} := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [r1, r2] at total
  change _ ≤ _ + ∑ q, (∑ k, a k q) * N.S {q}
  linarith
end
end QGS

#print axioms QGS.data_ineq
