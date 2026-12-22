import QGCFun

/-! # Theorem C, part 2: fractional cuts of a graph (no uncrossing is needed) -/

namespace QGC
open Finset QG

section
variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

/-- Total variation of `h` on the graph `w`; every edge is counted twice. -/
def tv (w : V → V → ℝ) (h : V → ℝ) : ℝ := ∑ u, ∑ v, w u v * |h u - h v|

theorem tv_ind {w : V → V → ℝ} (hs : ∀ u v, w u v = w v u) (U : Finset V) :
    tv w (ind U) = 2 * cut w U := by
  have sw : cut w U = ∑ u, ∑ v, if v ∈ U ∧ u ∉ U then w u v else 0 := by
    rw [cut_if, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs v u]
  rw [two_mul]
  nth_rewrite 2 [sw]
  rw [cut_if, tv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases a : u ∈ U <;> by_cases b : v ∈ U <;> simp [ind, a, b]

theorem tv_split (w : V → V → ℝ) (K : Finset V) (h : V → ℝ) :
    tv w h = tv (win w K) h + tv (wout w K) h := by
  simp only [tv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold win wout
  split_ifs <;> simp

theorem tv_congr_win (w : V → V → ℝ) (K : Finset V) {h h' : V → ℝ} (e : ∀ v ∈ K, h v = h' v) :
    tv (win w K) h = tv (win w K) h' := by
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold win
  split_ifs with a
  · rw [e u a.1, e v a.2]
  · simp

theorem tv_push (φ : V → Q) (w : V → V → ℝ) (h : Q → ℝ) :
    tv (push φ w) h = tv w (fun v => h (φ v)) := by
  have e : ∀ u v, w u v * |h (φ u) - h (φ v)|
      = ∑ a, ∑ b, if φ u = a ∧ φ v = b then w u v * |h a - h b| else 0 := by
    intro u v
    rw [Finset.sum_eq_single (φ u), Finset.sum_eq_single (φ v)]
    · simp
    · intro b _ hb; rw [if_neg]; exact fun h => hb h.2.symm
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha h.1.symm
    · simp
  simp only [tv, e, push, Finset.sum_mul, ite_mul, zero_mul]
  calc _ = ∑ a, ∑ u, ∑ b, ∑ v, (if φ u = a ∧ φ v = b then w u v * |h a - h b| else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ u, ∑ a, ∑ b, ∑ v, (if φ u = a ∧ φ v = b then w u v * |h a - h b| else 0) :=
        Finset.sum_comm
    _ = ∑ u, ∑ a, ∑ v, ∑ b, (if φ u = a ∧ φ v = b then w u v * |h a - h b| else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- The variation of a weighted sum of cuts is at most the weighted sum of their costs. -/
theorem tv_sum {w : V → V → ℝ} (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v)
    {R : Type} [Fintype R] (y : R → ℝ) (y0 : ∀ r, 0 ≤ y r) (C : R → Finset V) :
    tv w (fun v => ∑ r, y r * ind (C r) v) ≤ 2 * ∑ r, y r * cut w (C r) := by
  have e : 2 * ∑ r, y r * cut w (C r)
      = ∑ u, ∑ v, w u v * ∑ r, y r * |ind (C r) u - ind (C r) v| := by
    rw [Finset.mul_sum]
    have : ∀ r, 2 * (y r * cut w (C r)) = ∑ u, ∑ v, w u v * (y r * |ind (C r) u - ind (C r) v|) := by
      intro r
      rw [mul_left_comm, ← tv_ind hs, tv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  rw [e]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ?_ (h0 u v)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
  rw [← mul_sub, abs_mul, abs_of_nonneg (y0 r)]

section coarea
open MeasureTheory

/-- Co-area: if every level set of `h : V → [0, b]` costs at least `m`, then `h` costs `b m`. -/
theorem coarea {w : V → V → ℝ} (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) (m b : ℝ)
    (hb : 0 ≤ b) (h : V → ℝ)
    (hm : ∀ t, 0 < t → t ≤ b → m ≤ cut w (univ.filter fun v => t ≤ h v)) :
    2 * (b * m) ≤ tv w h := by
  let I : ℝ → ℝ → ℝ → ℝ := fun a b => (Set.Ioc a b).indicator (fun _ => (1 : ℝ))
  have Iint : ∀ a b, Integrable (I a b) := fun a b =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have Ival : ∀ a b, ∫ t, I a b t = max (b - a) 0 := fun a b => by
    simp only [I]
    rw [integral_indicator measurableSet_Ioc]
    simp [Measure.real, ENNReal.toReal_ofReal']
  have Inn : ∀ a b t, 0 ≤ I a b t := fun a b t => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have key : ∀ t, m * I 0 b t ≤ ∑ u, ∑ v, w u v * I (h v) (h u) t := by
    intro t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) b
    · have e : m * I 0 b t = m := by simp only [I, Set.indicator_of_mem ht, mul_one]
      rw [e]
      refine (hm t ht.1 ht.2).trans (le_of_eq ?_)
      rw [cut_if]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [I, Set.indicator, Set.mem_Ioc, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le, mul_ite, mul_one, mul_zero]
      simp only [and_comm]
    · have e : m * I 0 b t = 0 := by simp only [I, Set.indicator_of_notMem ht, mul_zero]
      rw [e]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (h0 _ _) (Inn _ _ _)
  have int1 : ∀ x y, Integrable (fun t => w x y * I (h y) (h x) t) := fun x y =>
    (Iint _ _).const_mul _
  have iA : Integrable (fun t => ∑ x, ∑ y, w x y * I (h y) (h x) t) :=
    integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => int1 x y
  have := integral_mono ((Iint 0 b).const_mul m) iA key
  rw [integral_const_mul, Ival,
    integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => int1 x y)] at this
  have e1 : ∀ x, ∫ t, ∑ y, w x y * I (h y) (h x) t = ∑ y, w x y * max (h x - h y) 0 := fun x => by
    rw [integral_finset_sum _ (fun y _ => int1 x y)]
    exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul, Ival]
  simp only [e1, sub_zero, max_eq_left hb] at this
  have e2 : tv w h = 2 * ∑ x, ∑ y, w x y * max (h x - h y) 0 := by
    rw [two_mul]
    nth_rewrite 2 [Finset.sum_comm]
    rw [tv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hs y x, ← mul_add]
    congr 1
    rcases le_total (h x) (h y) with k | k
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [e2]
  linarith
end coarea

/-- Boundary weight of `K` at the label `x`. -/
def WL (w : V → V → ℝ) (K : Finset V) (lab : V → Q) (x : Q) : ℝ :=
  ∑ u, if u ∈ K ∧ lab u = x then ∑ v, (if v ∉ K then w u v else 0) else 0

variable {w : V → V → ℝ} (K : Finset V) (lab : V → Q)

theorem WL_nonneg (h0 : ∀ u v, 0 ≤ w u v) (x : Q) : 0 ≤ WL w K lab x := by
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · refine Finset.sum_nonneg fun v _ => ?_
    split_ifs <;> simp [h0]
  · exact le_rfl

theorem WL_sum (t : Q → ℝ) : ∑ x, WL w K lab x * t x
    = ∑ u, ∑ v, if u ∈ K ∧ v ∉ K then w u v * t (lab u) else 0 := by
  simp only [WL, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (lab u)]
  · by_cases hu : u ∈ K
    · simp only [hu, true_and, if_true, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    · simp [hu]
  · intro x _ hx
    rw [if_neg (fun h => hx h.2.symm), zero_mul]
  · simp

/-- Changing a fractional cut inside `K` by `δ` costs at most `W · δ` outside. -/
theorem tv_wout (hs : ∀ u v, w u v = w v u) (h0 : ∀ u v, 0 ≤ w u v) {h O : V → ℝ} {δ : Q → ℝ}
    (hout : ∀ v, v ∉ K → h v = O v) (hin : ∀ v ∈ K, |h v - O v| ≤ δ (lab v)) :
    tv (wout w K) h ≤ tv (wout w K) O + 2 * ∑ x, WL w K lab x * δ x := by
  have e1 : 2 * ∑ x, WL w K lab x * δ x
      = (∑ u, ∑ v, if u ∈ K ∧ v ∉ K then w u v * δ (lab u) else 0)
        + ∑ u, ∑ v, if v ∈ K ∧ u ∉ K then w u v * δ (lab v) else 0 := by
    rw [WL_sum, two_mul, Finset.sum_comm (f := fun u v => if v ∈ K ∧ u ∉ K then w u v * δ (lab v)
      else 0)]
    congr 1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs v u]
  rw [e1, tv, tv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hw := h0 u v
  unfold wout
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · simp [hu, hv]
  · simp only [hu, hv, and_false, not_false_eq_true, and_true, if_false, if_true, not_true_eq_false,
      add_zero]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [hout v hv]
    linarith [abs_sub_le (h u) (O u) (O v), hin u hu]
  · simp only [hu, hv, false_and, and_true, not_false_eq_true, if_false, if_true, zero_add]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [hout u hu]
    have := hin v hv
    rw [abs_sub_comm] at this
    linarith [abs_sub_le (O u) (O v) (h v)]
  · simp [hu, hv, hout u hu, hout v hv]
end

section
variable {P Q : Type} [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- A fractional cut for `X` of mass `b`: `ψ` on the labels inside `K`, `O` outside. -/
theorem frac_K (N : Network P) (K : Finset N.V) (lab : N.V → Q) (X : Finset P) (b : ℝ) (hb : 0 ≤ b)
    (ψ p : Q → ℝ) (O : N.V → ℝ) (hO : ∀ v ∈ K, O v = p (lab v))
    (hin : ∀ q, N.term q ∈ K → ψ (lab (N.term q)) = if q ∈ X then b else 0)
    (hout : ∀ q, N.term q ∉ K → O (N.term q) = if q ∈ X then b else 0) :
    2 * (b * N.S X) ≤ tv (push lab (win N.w K)) ψ
      + 2 * ∑ x, WL N.w K lab x * |ψ x - p x| + tv (wout N.w K) O := by
  let h : N.V → ℝ := fun v => if v ∈ K then ψ (lab v) else O v
  have h1 : 2 * (b * N.S X) ≤ tv N.w h := by
    refine coarea N.w_symm N.w_nonneg _ _ hb h fun t t0 tb => N.S_le fun q => ?_
    have e : h (N.term q) = if q ∈ X then b else 0 := by
      by_cases k : N.term q ∈ K
      · simp only [h, if_pos k]; exact hin q k
      · simp only [h, if_neg k]; exact hout q k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
    by_cases k : q ∈ X
    · simp [k, tb]
    · simp [k, t0]
  rw [tv_split N.w K, tv_congr_win N.w K (h' := fun v => ψ (lab v)) (fun v hv => by simp [h, hv])]
    at h1
  have h2 := tv_wout (h := h) (O := O) (δ := fun x => |ψ x - p x|) K lab N.w_symm N.w_nonneg
    (fun v hv => by simp [h, hv]) (fun v hv => by simp [h, hv, hO v hv])
  rw [tv_push]
  linarith
end
end QGC
