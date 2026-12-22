import QGCGraph

/-! # Theorem C, part 3: the inequality opposite to a Farkas certificate -/

namespace QGC
open Finset QG

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The half cube in direction `i`. -/
def HH (i : ι) : Finset (Finset ι) := univ.filter fun x => i ∈ x

theorem dist_eq (z : ι → ℝ) (x y : Finset ι) :
    ∑ i, z i * |ind (HH i) x - ind (HH i) y| = zz z x + zz z y - 2 * zz z (x ∩ y) := by
  have e : ∀ s : Finset ι, zz z s = ∑ i, z i * (if i ∈ s then 1 else 0) := fun s => by
    simp [zz]
  rw [e, e, e, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp [HH, ind, a, b] <;> ring

theorem mono_abs {f : Finset ι → ℝ} (hf : Monotone f) (x y : Finset ι) :
    |f x - f y| ≤ f x + f y - 2 * f (x ∩ y) := by
  have h1 := hf (Finset.inter_subset_left (s₁ := x) (s₂ := y))
  have h2 := hf (Finset.inter_subset_right (s₁ := x) (s₂ := y))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `S₁, S₂` stand for `S(AZ₁), S(AZ₂)`; `T r`, `o r` for the trace on the cube and the outside cost
of the cut number `r`. `F₁, F₂, FA, FB` say that fractional cuts are not cheaper than cuts. -/
theorem dualC (c : Finset ι → Finset ι → ℝ) (hc : ∀ x y, 0 ≤ c x y) (cs : ∀ x y, c x y = c y x)
    (W : Finset ι → ℝ) (hW : ∀ x, 0 ≤ W x) (g SA SB S₁ S₂ : ℝ)
    {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
    (T₁ : R₁ → Finset (Finset ι)) (T₂ : R₂ → Finset (Finset ι))
    (hT₁ : ∀ r, univ ∈ T₁ r ∧ ∅ ∉ T₁ r) (hT₂ : ∀ r, univ ∈ T₂ r ∧ ∅ ∉ T₂ r)
    (o₁ : R₁ → ℝ) (o₂ : R₂ → ℝ)
    (F₁ : ∀ y : R₁ → ℝ, (∀ r, 0 ≤ y r) → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = ∑ r, y r →
      2 * ((∑ r, y r) * S₁) ≤ tv c ψ + 2 * ∑ x, W x * |ψ x - ∑ r, y r * ind (T₁ r) x|
        + 2 * ∑ r, y r * o₁ r)
    (F₂ : ∀ y : R₂ → ℝ, (∀ r, 0 ≤ y r) → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = ∑ r, y r →
      2 * ((∑ r, y r) * S₂) ≤ tv c ψ + 2 * ∑ x, W x * |ψ x - ∑ r, y r * ind (T₂ r) x|
        + 2 * ∑ r, y r * o₂ r)
    (FA : ∀ b, 0 ≤ b → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = b →
      2 * (b * SA) ≤ tv c ψ + 2 * ∑ x, W x * |ψ x|)
    (FB : ∀ b, 0 ≤ b → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = b →
      2 * (b * SB) ≤ tv c ψ + 2 * ∑ x, W x * |b - ψ x|)
    (hg : SA + SB = 2 * g + ∑ x, W x)
    (y₁ : R₁ → ℝ) (y10 : ∀ r, 0 ≤ y₁ r) (y₂ : R₂ → ℝ) (y20 : ∀ r, 0 ≤ y₂ r)
    (z : ι → ℝ) (z0 : ∀ i, 0 ≤ z i)
    (hd : ∀ x x', ∑ r, y₁ r * |ind (T₁ r) x - ind (T₁ r) x'|
      + ∑ r, y₂ r * |ind (T₂ r) x - ind (T₂ r) x'| ≤ ∑ i, z i * |ind (HH i) x - ind (HH i) x'|) :
    ∑ r, y₁ r * (S₁ - o₁ r - g) + ∑ r, y₂ r * (S₂ - o₂ r - g) ≤ ∑ i, z i * (cut c (HH i) - g) := by
  set b₁ := ∑ r, y₁ r with hb₁
  set b₂ := ∑ r, y₂ r with hb₂
  let p₁ : Finset ι → ℝ := fun x => ∑ r, y₁ r * ind (T₁ r) x
  let p₂ : Finset ι → ℝ := fun x => ∑ r, y₂ r * ind (T₂ r) x
  have a1 : p₁ ∅ = 0 := Finset.sum_eq_zero fun r _ => by simp [ind, (hT₁ r).2]
  have a2 : p₂ ∅ = 0 := Finset.sum_eq_zero fun r _ => by simp [ind, (hT₂ r).2]
  have a3 : p₁ univ = b₁ := Finset.sum_congr rfl fun r _ => by simp [ind, (hT₁ r).1]
  have a4 : p₂ univ = b₂ := Finset.sum_congr rfl fun r _ => by simp [ind, (hT₂ r).1]
  have l1 : ∀ x, 0 ≤ p₁ x ∧ p₁ x ≤ b₁ := fun x =>
    ⟨Finset.sum_nonneg fun r _ => mul_nonneg (y10 r) (ind_nonneg _ _),
      Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (y10 r) (ind_le_one _ _)⟩
  have l2 : ∀ x, 0 ≤ p₂ x ∧ p₂ x ≤ b₂ := fun x =>
    ⟨Finset.sum_nonneg fun r _ => mul_nonneg (y20 r) (ind_nonneg _ _),
      Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (y20 r) (ind_le_one _ _)⟩
  have d1 : ∀ x y, |p₁ x - p₁ y| ≤ ∑ r, y₁ r * |ind (T₁ r) x - ind (T₁ r) y| := fun x y => by
    simp only [p₁]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (y10 r)]
  have d2 : ∀ x y, |p₂ x - p₂ y| ≤ ∑ r, y₂ r * |ind (T₂ r) x - ind (T₂ r) y| := fun x y => by
    simp only [p₂]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (y20 r)]
  have H : ∀ x y, |p₁ x - p₁ y| + |p₂ x - p₂ y| ≤ zz z x + zz z y - 2 * zz z (x ∩ y) :=
    fun x y => by
      have := hd x y
      rw [dist_eq] at this
      linarith [d1 x y, d2 x y]
  have hβ : 0 ≤ zz z univ - b₁ - b₂ := by
    have := H univ ∅
    rw [a1, a2, a3, a4, Finset.inter_empty, zz_empty] at this
    linarith [le_abs_self (b₁ - 0), le_abs_self (b₂ - 0)]
  obtain ⟨ψ₁, ψ₂, p, q, m1, m2, m3, m4, n1, n2, n3, n4, u1, u2, u3, u4, sum, G⟩ :=
    four_functions z0 p₁ p₂ b₁ b₂ a1 a2 a3 a4 l1 l2 H
  set β := zz z univ - b₁ - b₂ with hβd
  have t1 := F₁ y₁ y10 ψ₁ n1 u1
  have t2 := F₂ y₂ y20 ψ₂ n2 u2
  have t3 := FA (β / 2) (by linarith) q n4 u4
  have t4 := FB (β / 2) (by linarith) p n3 u3
  -- total variation of the four functions
  have V : tv c ψ₁ + tv c ψ₂ + tv c p + tv c q ≤ 2 * ∑ i, z i * cut c (HH i) := by
    have e : 2 * ∑ i, z i * cut c (HH i)
        = ∑ x, ∑ y, c x y * ∑ i, z i * |ind (HH i) x - ind (HH i) y| := by
      rw [Finset.mul_sum]
      have : ∀ i, 2 * (z i * cut c (HH i))
          = ∑ x, ∑ y, c x y * (z i * |ind (HH i) x - ind (HH i) y|) := by
        intro i
        rw [mul_left_comm, ← tv_ind cs, tv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    rw [e]
    simp only [tv, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add, dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ (hc x y)
    linarith [mono_abs m1 x y, mono_abs m2 x y, mono_abs m3 x y, mono_abs m4 x y, sum x, sum y,
      sum (x ∩ y)]
  -- total change at the boundary
  have B : ∑ x, W x * |ψ₁ x - p₁ x| + ∑ x, W x * |ψ₂ x - p₂ x| + ∑ x, W x * |q x|
      + ∑ x, W x * |β / 2 - p x| ≤ β / 2 * ∑ x, W x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have q0 : 0 ≤ q x := n4 ▸ m4 (Finset.empty_subset x)
    have pβ : p x ≤ β / 2 := u3 ▸ m3 (Finset.subset_univ x)
    rw [abs_of_nonneg q0, abs_of_nonneg (by linarith : 0 ≤ β / 2 - p x), ← mul_add, ← mul_add,
      ← mul_add, mul_comm (β / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith [G x]) (hW x)
  have hg' : β / 2 * SA + β / 2 * SB = β * g + β / 2 * ∑ x, W x := by
    rw [← mul_add, hg]; ring
  have r1 : ∑ r, y₁ r * (S₁ - o₁ r - g) = b₁ * S₁ - ∑ r, y₁ r * o₁ r - b₁ * g := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hb₁]
  have r2 : ∑ r, y₂ r * (S₂ - o₂ r - g) = b₂ * S₂ - ∑ r, y₂ r * o₂ r - b₂ * g := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hb₂]
  have r3 : ∑ i, z i * (cut c (HH i) - g) = ∑ i, z i * cut c (HH i) - zz z univ * g := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, zz]
  have r4 : β * g = zz z univ * g - b₁ * g - b₂ * g := by rw [hβd]; ring
  change _ ≤ tv c ψ₁ + 2 * ∑ x, W x * |ψ₁ x - p₁ x| + _ at t1
  change _ ≤ tv c ψ₂ + 2 * ∑ x, W x * |ψ₂ x - p₂ x| + _ at t2
  rw [r1, r2, r3]
  linarith
end
end QGC
