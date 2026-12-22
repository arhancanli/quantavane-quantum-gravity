import QGGraph

/-! # Theorem C, part 1: four increasing functions on a cube of any finite dimension

The cube is `Finset ι` (label = set of directions), `A` is `univ`, `B` is `∅`.
"Maximum over all paths" in the paper proof is replaced by "least function with the wanted
properties" (`env`), which exists because these properties pass to infima. -/

namespace QGC
open Finset QG

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `z(x)` = sum of `z i` over the directions `i ∈ x`. -/
def zz (z : ι → ℝ) (x : Finset ι) : ℝ := ∑ i ∈ x, z i

theorem zz_empty (z : ι → ℝ) : zz z ∅ = 0 := by simp [zz]

theorem zz_mono {z : ι → ℝ} (z0 : ∀ i, 0 ≤ z i) : Monotone (zz z) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => z0 i

theorem zz_ui (z : ι → ℝ) (x y : Finset ι) : zz z (x ∪ y) + zz z (x ∩ y) = zz z x + zz z y :=
  Finset.sum_union_inter

theorem zz_compl (z : ι → ℝ) (x : Finset ι) : zz z xᶜ = zz z univ - zz z x := by
  have := Finset.sum_add_sum_compl x z
  unfold zz; linarith

/-- The least function `f ≥ a` such that `f` and `τ - f` are both increasing. -/
theorem env (τ a : Finset ι → ℝ) (hτ : Monotone τ) :
    ∃ f : Finset ι → ℝ, (∀ x, a x ≤ f x) ∧ Monotone f ∧ Monotone (fun x => τ x - f x) ∧
      ∀ φ : Finset ι → ℝ, (∀ x, a x ≤ φ x) → Monotone φ → Monotone (fun x => τ x - φ x) →
        ∀ x, f x ≤ φ x := by
  let C : Set (Finset ι → ℝ) :=
    {φ | (∀ x, a x ≤ φ x) ∧ Monotone φ ∧ Monotone (fun x => τ x - φ x)}
  have hne : Nonempty C := ⟨⟨fun _ => univ.sup' univ_nonempty a,
    fun x => Finset.le_sup' a (mem_univ x), monotone_const, fun x y h => by
      have := hτ h
      dsimp only; linarith⟩⟩
  have bdd : ∀ x, BddBelow (Set.range fun φ : C => φ.1 x) := fun x =>
    ⟨a x, by rintro _ ⟨φ, rfl⟩; exact φ.2.1 x⟩
  refine ⟨fun x => ⨅ φ : C, φ.1 x, fun x => le_ciInf fun φ => φ.2.1 x, fun x y h => ?_,
    fun x y h => ?_, fun φ h1 h2 h3 x => ciInf_le (bdd x) (⟨φ, h1, h2, h3⟩ : C)⟩
  · exact le_ciInf fun φ => (ciInf_le (bdd x) φ).trans (φ.2.2.1 h)
  · have : (⨅ φ : C, φ.1 y) - (τ y - τ x) ≤ ⨅ φ : C, φ.1 x := le_ciInf fun φ => by
      have h1 := ciInf_le (bdd y) φ
      have h2 := φ.2.2.2 h
      dsimp only at h1 h2
      linarith
    dsimp only; linarith

/-- Step 1 of the paper proof (adding only). -/
theorem add_only {z : ι → ℝ} (z0 : ∀ i, 0 ≤ z i) (p₁ p₂ : Finset ι → ℝ) (b₁ b₂ : ℝ)
    (e₁ : p₁ ∅ = 0) (e₂ : p₂ ∅ = 0) (u₁ : p₁ univ = b₁) (u₂ : p₂ univ = b₂)
    (l₁ : ∀ x, p₁ x ≤ b₁) (l₂ : ∀ x, p₂ x ≤ b₂)
    (H : ∀ x y, |p₁ x - p₁ y| + |p₂ x - p₂ y| ≤ zz z x + zz z y - 2 * zz z (x ∩ y)) :
    ∃ f₁ f₂ : Finset ι → ℝ, (∀ x, p₁ x ≤ f₁ x) ∧ (∀ x, p₂ x ≤ f₂ x) ∧ Monotone f₁ ∧
      Monotone f₂ ∧ Monotone (fun x => zz z x - f₁ x - f₂ x) ∧ f₁ ∅ = 0 ∧ f₂ ∅ = 0 ∧
      f₁ univ = b₁ ∧ f₂ univ = b₂ := by
  have zm := zz_mono z0
  have H0 : ∀ x, p₁ x + p₂ x ≤ zz z x := fun x => by
    have := H x ∅
    rw [e₁, e₂, Finset.inter_empty, zz_empty] at this
    linarith [le_abs_self (p₁ x - 0), le_abs_self (p₂ x - 0)]
  have K : ∀ x y, p₁ x + p₂ y ≤ zz z (x ∪ y) := fun x y => by
    have := H x y
    linarith [H0 x, H0 y, zz_ui z x y, le_abs_self (p₁ x - p₁ y), neg_abs_le (p₂ x - p₂ y)]
  obtain ⟨f₁, a1, a2, a3, a4⟩ := env (zz z) p₁ zm
  have f1y : ∀ y, f₁ y ≤ zz z y - p₂ y := fun y => by
    have := a4 (fun x => zz z (x ∪ y) - p₂ y) (fun x => by linarith [K x y])
      (fun x x' h => by
        have := zm (show x ∪ y ≤ x' ∪ y from Finset.union_subset_union_left h)
        dsimp only; linarith)
      (fun x x' h => by
        have := zm (show x ∩ y ≤ x' ∩ y from Finset.inter_subset_inter_right h)
        dsimp only; linarith [zz_ui z x y, zz_ui z x' y]) y
    simpa using this
  obtain ⟨f₂, c1, c2, c3, c4⟩ := env (fun x => zz z x - f₁ x) p₂ a3
  refine ⟨f₁, f₂, a1, c1, a2, c2, c3, ?_, ?_, ?_, ?_⟩
  · have := f1y ∅
    rw [zz_empty, e₂] at this
    linarith [a1 ∅]
  · have := c4 (fun x => zz z x - f₁ x) (fun x => by linarith [f1y x]) a3
      (fun _ _ _ => by simp) ∅
    try dsimp only at this
    rw [zz_empty] at this
    linarith [a1 ∅, c1 ∅]
  · refine le_antisymm (a4 (fun _ => b₁) l₁ monotone_const (fun x y h => ?_) univ) (u₁ ▸ a1 univ)
    have := zm h
    dsimp only; linarith
  · refine le_antisymm (c4 (fun _ => b₂) l₂ monotone_const (fun x y h => ?_) univ) (u₂ ▸ c1 univ)
    have := a3 h
    dsimp only at this ⊢; linarith

/-- Steps 1-4: the functions `psi_1, psi_2, p, q` with the inequality (G). -/
theorem four_functions {z : ι → ℝ} (z0 : ∀ i, 0 ≤ z i) (p₁ p₂ : Finset ι → ℝ) (b₁ b₂ : ℝ)
    (e₁ : p₁ ∅ = 0) (e₂ : p₂ ∅ = 0) (u₁ : p₁ univ = b₁) (u₂ : p₂ univ = b₂)
    (l₁ : ∀ x, 0 ≤ p₁ x ∧ p₁ x ≤ b₁) (l₂ : ∀ x, 0 ≤ p₂ x ∧ p₂ x ≤ b₂)
    (H : ∀ x y, |p₁ x - p₁ y| + |p₂ x - p₂ y| ≤ zz z x + zz z y - 2 * zz z (x ∩ y)) :
    ∃ ψ₁ ψ₂ p q : Finset ι → ℝ, Monotone ψ₁ ∧ Monotone ψ₂ ∧ Monotone p ∧ Monotone q ∧
      ψ₁ ∅ = 0 ∧ ψ₂ ∅ = 0 ∧ p ∅ = 0 ∧ q ∅ = 0 ∧ ψ₁ univ = b₁ ∧ ψ₂ univ = b₂ ∧
      p univ = (zz z univ - b₁ - b₂) / 2 ∧ q univ = (zz z univ - b₁ - b₂) / 2 ∧
      (∀ x, ψ₁ x + ψ₂ x + p x + q x = zz z x) ∧
      ∀ x, |ψ₁ x - p₁ x| + |ψ₂ x - p₂ x| ≤ p x - q x := by
  obtain ⟨f₁, f₂, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := add_only z0 p₁ p₂ b₁ b₂ e₁ e₂ u₁ u₂
    (fun x => (l₁ x).2) (fun x => (l₂ x).2) H
  -- Step 2 (removing only) = Step 1 for the mirror image
  obtain ⟨h₁, h₂, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := add_only z0 (fun x => b₁ - p₁ xᶜ)
    (fun x => b₂ - p₂ xᶜ) b₁ b₂ (by simp [u₁]) (by simp [u₂]) (by simp [e₁]) (by simp [e₂])
    (fun x => by linarith [(l₁ xᶜ).1]) (fun x => by linarith [(l₂ xᶜ).1]) (fun x y => by
      have h := H xᶜ yᶜ
      have i1 : xᶜ ∩ yᶜ = (x ∪ y)ᶜ := by rw [Finset.compl_union]
      rw [i1, zz_compl, zz_compl, zz_compl] at h
      have j1 : |b₁ - p₁ xᶜ - (b₁ - p₁ yᶜ)| = |p₁ xᶜ - p₁ yᶜ| := by
        rw [abs_sub_comm (p₁ xᶜ)]; congr 1; ring
      have j2 : |b₂ - p₂ xᶜ - (b₂ - p₂ yᶜ)| = |p₂ xᶜ - p₂ yᶜ| := by
        rw [abs_sub_comm (p₂ xᶜ)]; congr 1; ring
      rw [j1, j2]
      linarith [zz_ui z x y])
  let g₁ : Finset ι → ℝ := fun x => b₁ - h₁ xᶜ
  let g₂ : Finset ι → ℝ := fun x => b₂ - h₂ xᶜ
  have g1p : ∀ x, g₁ x ≤ p₁ x := fun x => by
    have := c1 xᶜ; rw [compl_compl] at this; simp only [g₁]; linarith
  have g2p : ∀ x, g₂ x ≤ p₂ x := fun x => by
    have := c2 xᶜ; rw [compl_compl] at this; simp only [g₂]; linarith
  have g1m : Monotone g₁ := fun x y h => by
    have := c3 (Finset.compl_subset_compl.2 h); simp only [g₁]; linarith
  have g2m : Monotone g₂ := fun x y h => by
    have := c4 (Finset.compl_subset_compl.2 h); simp only [g₂]; linarith
  have g1e : g₁ ∅ = 0 := by simp [g₁, c8]
  have g2e : g₂ ∅ = 0 := by simp [g₂, c9]
  have g1u : g₁ univ = b₁ := by simp [g₁, c6]
  have g2u : g₂ univ = b₂ := by simp [g₂, c7]
  have fz : ∀ x, f₁ x + f₂ x ≤ zz z x := fun x => by
    have := a5 (Finset.empty_subset x)
    dsimp only at this
    rw [zz_empty, a6, a7] at this; linarith
  have gz : ∀ x, (b₁ - g₁ x) + (b₂ - g₂ x) ≤ zz z univ - zz z x := fun x => by
    have := c5 (Finset.empty_subset xᶜ)
    dsimp only at this
    rw [zz_empty, c6, c7, zz_compl] at this
    simp only [g₁, g₂]; linarith
  -- Step 3
  let ψ₁ : Finset ι → ℝ := fun x => (f₁ x + g₁ x) / 2
  let ψ₂ : Finset ι → ℝ := fun x => (f₂ x + g₂ x) / 2
  let t : Finset ι → ℝ := fun x => zz z x - ψ₁ x - ψ₂ x
  let e : Finset ι → ℝ := fun x => |ψ₁ x - p₁ x| + |ψ₂ x - p₂ x|
  have tm : Monotone t := fun x y h => by
    have h1 := a5 h
    have h2 := c5 (Finset.compl_subset_compl.2 h)
    dsimp only at h1 h2
    rw [zz_compl, zz_compl] at h2
    simp only [t, ψ₁, ψ₂, g₁, g₂]; linarith
  have eb : ∀ x, e x ≤ (f₁ x - g₁ x) / 2 + (f₂ x - g₂ x) / 2 := fun x => by
    refine add_le_add (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> simp only [ψ₁, ψ₂] <;>
      linarith [a1 x, a2 x, g1p x, g2p x]
  have et : ∀ x, e x ≤ t x := fun x => by
    have := eb x; have := fz x
    simp only [t, ψ₁, ψ₂]; linarith
  have eβ : ∀ x, t x + e x ≤ zz z univ - b₁ - b₂ := fun x => by
    have := eb x; have := gz x
    simp only [t, ψ₁, ψ₂]; linarith
  have t0 : t ∅ = 0 := by simp only [t, ψ₁, ψ₂]; rw [zz_empty, a6, a7, g1e, g2e]; ring
  have tu : t univ = zz z univ - b₁ - b₂ := by
    simp only [t, ψ₁, ψ₂]; rw [a8, a9, g1u, g2u]; ring
  have en : ∀ x, 0 ≤ e x := fun x => add_nonneg (abs_nonneg _) (abs_nonneg _)
  -- Step 4
  obtain ⟨p, d1, d2, d3, d4⟩ := env t (fun x => (t x + e x) / 2) tm
  have p0 : p ∅ = 0 := by
    have h1 := d4 t (fun x => by linarith [et x]) tm (fun _ _ _ => by simp) ∅
    have h2 := d1 ∅
    have h3 := en ∅
    try dsimp only at h2
    linarith
  have pu : p univ = (zz z univ - b₁ - b₂) / 2 := by
    have h1 := d4 (fun _ => (zz z univ - b₁ - b₂) / 2) (fun x => by linarith [eβ x])
      monotone_const (fun x y h => by have := tm h; dsimp only; linarith) univ
    have h2 := d1 univ
    have h3 := en univ
    try dsimp only at h1 h2
    linarith
  refine ⟨ψ₁, ψ₂, p, fun x => t x - p x, fun x y h => ?_, fun x y h => ?_, d2, d3, ?_, ?_, p0, ?_,
    ?_, ?_, pu, ?_, fun x => ?_, fun x => ?_⟩
  · have := a3 h; have := g1m h; simp only [ψ₁]; linarith
  · have := a4 h; have := g2m h; simp only [ψ₂]; linarith
  · simp [ψ₁, a6, g1e]
  · simp [ψ₂, a7, g2e]
  · simp only [t0, p0, sub_zero]
  · simp only [ψ₁, a8, g1u]; ring
  · simp only [ψ₂, a9, g2u]; ring
  · simp only [tu, pu]; ring
  · simp only [t]; ring
  · have := d1 x
    change e x ≤ _
    dsimp only at this ⊢
    linarith
end
end QGC
