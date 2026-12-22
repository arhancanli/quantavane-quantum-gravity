import QGCLocal

/-! # Theorem L, part 1: three increasing functions that leave room for `n`

`P` comes from the one chain of regions `A Z`, `n` from the regions without `A`, `B`. -/

namespace QGL
open Finset QG QGC

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The increasing hull `f` of `P` leaves the room `z - f ≥ n`. -/
theorem hull {z : ι → ℝ} (z0 : ∀ i, 0 ≤ z i) (P n : Finset ι → ℝ) (b : ℝ)
    (e₁ : P ∅ = 0) (e₂ : n ∅ = 0) (u₁ : P univ = b) (l₁ : ∀ x, P x ≤ b)
    (H : ∀ x y, |P x - P y| + |n x - n y| ≤ zz z x + zz z y - 2 * zz z (x ∩ y)) :
    ∃ f : Finset ι → ℝ, (∀ x, P x ≤ f x) ∧ Monotone f ∧ Monotone (fun x => zz z x - f x) ∧
      f ∅ = 0 ∧ f univ = b ∧ ∀ x, f x + n x ≤ zz z x := by
  have zm := zz_mono z0
  have H0 : ∀ x, P x + n x ≤ zz z x := fun x => by
    have := H x ∅
    rw [e₁, e₂, Finset.inter_empty, zz_empty] at this
    linarith [le_abs_self (P x - 0), le_abs_self (n x - 0)]
  have K : ∀ x y, P x + n y ≤ zz z (x ∪ y) := fun x y => by
    have := H x y
    linarith [H0 x, H0 y, zz_ui z x y, le_abs_self (P x - P y), neg_abs_le (n x - n y)]
  obtain ⟨f, a1, a2, a3, a4⟩ := env (zz z) P zm
  have fy : ∀ y, f y + n y ≤ zz z y := fun y => by
    have := a4 (fun x => zz z (x ∪ y) - n y) (fun x => by linarith [K x y])
      (fun x x' h => by
        have := zm (show x ∪ y ≤ x' ∪ y from Finset.union_subset_union_left h)
        dsimp only; linarith)
      (fun x x' h => by
        have := zm (show x ∩ y ≤ x' ∩ y from Finset.inter_subset_inter_right h)
        dsimp only; linarith [zz_ui z x y, zz_ui z x' y]) y
    simp only [Finset.union_self] at this
    linarith
  refine ⟨f, a1, a2, a3, ?_, ?_, fy⟩
  · have := fy ∅
    rw [zz_empty, e₂] at this
    linarith [a1 ∅]
  · refine le_antisymm (a4 (fun _ => b) l₁ monotone_const (fun x y h => ?_) univ) (u₁ ▸ a1 univ)
    have := zm h
    dsimp only; linarith

theorem three_functions {z : ι → ℝ} (z0 : ∀ i, 0 ≤ z i) (P n : Finset ι → ℝ) (b : ℝ)
    (e₁ : P ∅ = 0) (u₁ : P univ = b) (l₁ : ∀ x, 0 ≤ P x ∧ P x ≤ b)
    (n0 : ∀ x, 0 ≤ n x) (e₂ : n ∅ = 0) (u₂ : n univ = 0)
    (H : ∀ x y, |P x - P y| + |n x - n y| ≤ zz z x + zz z y - 2 * zz z (x ∩ y)) :
    ∃ ψ p q : Finset ι → ℝ, Monotone ψ ∧ Monotone p ∧ Monotone q ∧
      ψ ∅ = 0 ∧ p ∅ = 0 ∧ q ∅ = 0 ∧ ψ univ = b ∧
      p univ = (zz z univ - b) / 2 ∧ q univ = (zz z univ - b) / 2 ∧
      (∀ x, ψ x + p x + q x = zz z x) ∧ ∀ x, |ψ x - P x| + n x ≤ p x - q x := by
  obtain ⟨f, a1, a3, a5, a6, a8, a10⟩ := hull z0 P n b e₁ e₂ u₁ (fun x => (l₁ x).2) H
  -- the mirror image
  obtain ⟨h, c1, c3, c5, c6, c8, c10⟩ := hull z0 (fun x => b - P xᶜ) (fun x => n xᶜ) b
    (by simp [u₁]) (by simp [u₂]) (by simp [e₁]) (fun x => by linarith [(l₁ xᶜ).1]) (fun x y => by
      have k := H xᶜ yᶜ
      have i1 : xᶜ ∩ yᶜ = (x ∪ y)ᶜ := by rw [Finset.compl_union]
      rw [i1, zz_compl, zz_compl, zz_compl] at k
      have j1 : |b - P xᶜ - (b - P yᶜ)| = |P xᶜ - P yᶜ| := by
        rw [abs_sub_comm (P xᶜ)]; congr 1; ring
      rw [j1]
      linarith [zz_ui z x y])
  let g : Finset ι → ℝ := fun x => b - h xᶜ
  have gp : ∀ x, g x ≤ P x := fun x => by
    have := c1 xᶜ; rw [compl_compl] at this; simp only [g]; linarith
  have gm : Monotone g := fun x y k => by
    have := c3 (Finset.compl_subset_compl.2 k); simp only [g]; linarith
  have ge : g ∅ = 0 := by simp [g, c8]
  have gu : g univ = b := by simp [g, c6]
  have gz : ∀ x, (b - g x) + n x ≤ zz z univ - zz z x := fun x => by
    have := c10 xᶜ
    rw [compl_compl, zz_compl] at this
    simp only [g]; linarith
  let ψ : Finset ι → ℝ := fun x => (f x + g x) / 2
  let t : Finset ι → ℝ := fun x => zz z x - ψ x
  let e : Finset ι → ℝ := fun x => |ψ x - P x| + n x
  have tm : Monotone t := fun x y k => by
    have h1 := a5 k
    have h2 := c5 (Finset.compl_subset_compl.2 k)
    dsimp only at h1 h2
    rw [zz_compl, zz_compl] at h2
    simp only [t, ψ, g]; linarith
  have eb : ∀ x, e x ≤ (f x - g x) / 2 + n x := fun x => by
    refine add_le_add (abs_le.2 ⟨?_, ?_⟩) le_rfl <;> simp only [ψ] <;> linarith [a1 x, gp x]
  have et : ∀ x, e x ≤ t x := fun x => by
    have := eb x; have := a10 x
    simp only [t, ψ]; linarith
  have eβ : ∀ x, t x + e x ≤ zz z univ - b := fun x => by
    have := eb x; have := gz x
    simp only [t, ψ]; linarith
  have t0 : t ∅ = 0 := by simp only [t, ψ]; rw [zz_empty, a6, ge]; ring
  have tu : t univ = zz z univ - b := by simp only [t, ψ]; rw [a8, gu]; ring
  have en : ∀ x, 0 ≤ e x := fun x => add_nonneg (abs_nonneg _) (n0 x)
  obtain ⟨p, d1, d2, d3, d4⟩ := env t (fun x => (t x + e x) / 2) tm
  have p0 : p ∅ = 0 := by
    have h1 := d4 t (fun x => by linarith [et x]) tm (fun _ _ _ => by simp) ∅
    have h2 := d1 ∅
    have h3 := en ∅
    try dsimp only at h2
    linarith
  have pu : p univ = (zz z univ - b) / 2 := by
    have h1 := d4 (fun _ => (zz z univ - b) / 2) (fun x => by linarith [eβ x])
      monotone_const (fun x y h => by have := tm h; dsimp only; linarith) univ
    have h2 := d1 univ
    have h3 := en univ
    try dsimp only at h1 h2
    linarith
  refine ⟨ψ, p, fun x => t x - p x, fun x y k => ?_, d2, d3, ?_, p0, ?_, ?_, pu, ?_, fun x => ?_,
    fun x => ?_⟩
  · have := a3 k; have := gm k; simp only [ψ]; linarith
  · simp [ψ, a6, ge]
  · simp only [t0, p0, sub_zero]
  · simp only [ψ, a8, gu]; ring
  · simp only [tu, pu]; ring
  · simp only [t]; ring
  · have := d1 x
    change e x ≤ _
    dsimp only at this ⊢
    linarith

/-- The inequality opposite to a Farkas certificate. `v r` = entropy minus outside cost of the row
`r` of the chain; the rows `j` are the sets `T₀ j` of labels without `A`, `B`. -/
theorem dualL (c : Finset ι → Finset ι → ℝ) (hc : ∀ x y, 0 ≤ c x y) (cs : ∀ x y, c x y = c y x)
    (W : Finset ι → ℝ) (hW : ∀ x, 0 ≤ W x) (g SA SB : ℝ)
    {R R₀ : Type} [Fintype R] [Fintype R₀]
    (T : R → Finset (Finset ι)) (T₀ : R₀ → Finset (Finset ι))
    (hT : ∀ r, univ ∈ T r ∧ ∅ ∉ T r) (hT₀ : ∀ j, univ ∉ T₀ j ∧ ∅ ∉ T₀ j) (v : R → ℝ)
    (F : ∀ y : R → ℝ, (∀ r, 0 ≤ y r) → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = ∑ r, y r →
      2 * ∑ r, y r * v r ≤ tv c ψ + 2 * ∑ x, W x * |ψ x - ∑ r, y r * ind (T r) x|)
    (FA : ∀ b, 0 ≤ b → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = b →
      2 * (b * SA) ≤ tv c ψ + 2 * ∑ x, W x * |ψ x|)
    (FB : ∀ b, 0 ≤ b → ∀ ψ : Finset ι → ℝ, ψ ∅ = 0 → ψ univ = b →
      2 * (b * SB) ≤ tv c ψ + 2 * ∑ x, W x * |b - ψ x|)
    (hg : SA + SB = 2 * g + ∑ x, W x)
    (y : R → ℝ) (y0 : ∀ r, 0 ≤ y r) (m : R₀ → ℝ) (m0 : ∀ j, 0 ≤ m j)
    (z : ι → ℝ) (z0 : ∀ i, 0 ≤ z i)
    (hd : ∀ x x', ∑ r, y r * |ind (T r) x - ind (T r) x'|
      + ∑ j, m j * |ind (T₀ j) x - ind (T₀ j) x'| ≤ ∑ i, z i * |ind (HH i) x - ind (HH i) x'|) :
    ∑ r, y r * (v r - g) + ∑ j, m j * (∑ x, W x * ind (T₀ j) x)
      ≤ ∑ i, z i * (cut c (HH i) - g) := by
  set b := ∑ r, y r with hb
  let P : Finset ι → ℝ := fun x => ∑ r, y r * ind (T r) x
  let n : Finset ι → ℝ := fun x => ∑ j, m j * ind (T₀ j) x
  have a1 : P ∅ = 0 := Finset.sum_eq_zero fun r _ => by simp [ind, (hT r).2]
  have a2 : n ∅ = 0 := Finset.sum_eq_zero fun r _ => by simp [ind, (hT₀ r).2]
  have a3 : P univ = b := Finset.sum_congr rfl fun r _ => by simp [ind, (hT r).1]
  have a4 : n univ = 0 := Finset.sum_eq_zero fun r _ => by simp [ind, (hT₀ r).1]
  have l1 : ∀ x, 0 ≤ P x ∧ P x ≤ b := fun x =>
    ⟨Finset.sum_nonneg fun r _ => mul_nonneg (y0 r) (ind_nonneg _ _),
      Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (y0 r) (ind_le_one _ _)⟩
  have l2 : ∀ x, 0 ≤ n x := fun x =>
    Finset.sum_nonneg fun r _ => mul_nonneg (m0 r) (ind_nonneg _ _)
  have d : ∀ {S : Type} [Fintype S] (u : S → ℝ) (_ : ∀ r, 0 ≤ u r) (T : S → Finset (Finset ι)) x x',
      |∑ r, u r * ind (T r) x - ∑ r, u r * ind (T r) x'|
        ≤ ∑ r, u r * |ind (T r) x - ind (T r) x'| := by
    intro S _ u u0 T x x'
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (u0 r)]
  have H : ∀ x y, |P x - P y| + |n x - n y| ≤ zz z x + zz z y - 2 * zz z (x ∩ y) :=
    fun x x' => by
      have := hd x x'
      rw [dist_eq] at this
      exact (add_le_add (d y y0 T x x') (d m m0 T₀ x x')).trans this
  have hβ : 0 ≤ zz z univ - b := by
    have := H univ ∅
    rw [a1, a2, a3, a4, Finset.inter_empty, zz_empty] at this
    linarith [le_abs_self (b - 0), abs_nonneg ((0 : ℝ) - 0)]
  obtain ⟨ψ, p, q, m1, m3, m4, n1, n3, n4, u1, u3, u4, sum, G⟩ :=
    three_functions z0 P n b a1 a3 l1 l2 a2 a4 H
  set β := zz z univ - b with hβd
  have t1 := F y y0 ψ n1 u1
  have t3 := FA (β / 2) (by linarith) q n4 u4
  have t4 := FB (β / 2) (by linarith) p n3 u3
  have V : tv c ψ + tv c p + tv c q ≤ 2 * ∑ i, z i * cut c (HH i) := by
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
    rw [← mul_add, ← mul_add, dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ (hc x y)
    linarith [mono_abs m1 x y, mono_abs m3 x y, mono_abs m4 x y, sum x, sum y, sum (x ∩ y)]
  -- the rows without `A`, `B` are paid for by `n`
  have Bn : ∑ j, m j * (∑ x, W x * ind (T₀ j) x) = ∑ x, W x * n x := by
    simp only [n, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  have B : ∑ x, W x * |ψ x - P x| + ∑ x, W x * |q x| + ∑ x, W x * |β / 2 - p x|
      + ∑ x, W x * n x ≤ β / 2 * ∑ x, W x := by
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
  have r1 : ∑ r, y r * (v r - g) = ∑ r, y r * v r - b * g := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hb]
  have r3 : ∑ i, z i * (cut c (HH i) - g) = ∑ i, z i * cut c (HH i) - zz z univ * g := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, zz]
  have r4 : β * g = zz z univ * g - b * g := by rw [hβd]; ring
  change _ ≤ tv c ψ + 2 * ∑ x, W x * |ψ x - P x| at t1
  rw [r1, r3, Bn]
  linarith
end
end QGL
